"""
HOERewriteProgramV2 — HOERewrite oracle injected at a random intermediate node.

Architecture (mirrors UDFRewriteProgram / PS2):

    Pick a random unary node in the DAG as 'lift_node'.
    Find a native array column of the required element type in lift_node's parent.

    lift_node's original op is replaced by:
        lift_name = parent.withColumnRenamed(arr_col, '_arr')
                          .withColumn('_v', lhs_expr)   # Q1
        lift_name = parent.withColumnRenamed(arr_col, '_arr')
                          .withColumn('_v', rhs_expr)   # Q2

    All nodes before lift_node are identical in Q1 and Q2.
    All nodes after lift_node are identical in Q1 and Q2 (decided against the
    new schema that includes _arr and _v).
    Comparison is at the sink.

Contrast with HOERewriteProgram (V1):
    V1 always applies at the sink via F.array(int_col1, int_col2, ...).
    V2 applies at any intermediate node using a native upstream array column.
"""

from dataclasses import dataclass, replace as _dc_replace
from typing import Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.shape import (
    Table, ArrayColumn, IntColumn, BoolColumn,
)
from generator.util import sample_from
from error.Error import GenerationError, UnsupportedVersionError
from pbt.Spark.HOERewrite.HOEPair import make_pair, ALL_PAIR_NAMES, HOEPair

_ANY_PRIMITIVE_TYPES = ['int', 'float', 'double', 'string', 'bool']


def _result_col(result_kind: str, elem_type: str):
    """Return a Column instance representing the _v result column."""
    if result_kind == 'bool':
        return BoolColumn(name='_v', nullable=True)
    if result_kind == 'int':
        return IntColumn(name='_v', nullable=True)
    if result_kind == 'array':
        from generator.shape import FloatColumn, StringColumn, DoubleColumn
        _elem_cls = {
            'int': IntColumn, 'float': FloatColumn, 'double': DoubleColumn,
            'string': StringColumn, 'bool': BoolColumn,
        }.get(elem_type, IntColumn)
        return ArrayColumn(
            name='_v',
            element_type=_elem_cls(name=None, nullable=False),
            nullable=True,
        )
    # fallback
    return IntColumn(name='_v', nullable=True)


@dataclass
class HOERewriteProgramV2(Program):
    """HOERewrite test using a native array column at a random intermediate node."""

    @property
    def _hoe_version(self):
        return "3.1"

    def get_test(
        self,
        p: Optional[str] = None,
        use_special: bool = True,
        dag_depth: int = 3,
        mode: str = 'listing',
        pair_class: Optional[type] = None,
    ) -> str:
        """Generate a HOERewrite test injected at a random intermediate DAG node.

        Raises:
            UnsupportedVersionError: PySpark < 3.1.
            GenerationError: no unary candidates, or no array<elem_type> col in parent.
        """
        def _parse(v):
            parts = tuple(int(x) for x in v.split('.'))
            return parts + (0,) * (3 - len(parts))
        if _parse(self.ctx.pyspark_version) < (3, 1, 0):
            raise UnsupportedVersionError(
                "HOERewriteV2", self._hoe_version, self.ctx.pyspark_version
            )

        self.ctx.allow_nan  = use_special
        self.ctx.allow_inf  = use_special
        self.ctx.allow_null = use_special

        # 1. Pick pair to know element_type
        if pair_class is not None:
            pair = pair_class().decide_parameters()
            pair_name = pair_class.__name__
        elif p is None:
            pair_name = sample_from(ALL_PAIR_NAMES)
            pair = make_pair(pair_name)
        elif p in ALL_PAIR_NAMES:
            pair_name = p
            pair = make_pair(pair_name)
        else:
            raise GenerationError(f"Unknown HOE pair '{p}'. Available: {ALL_PAIR_NAMES}")

        elem_type = getattr(pair, 'element_type', 'any')
        if elem_type == 'any':
            elem_type = sample_from(_ANY_PRIMITIVE_TYPES)
        req = f'array<{elem_type}>'   # Table.get_columns handles 'array<any>' too

        # 2. Generate DAG (sources only — unary/binary ops decided below in order)
        self.dag = BinaryTreeDAGGen(depth=dag_depth).sample_dag()

        # 3. Pick a random unary lift_node
        candidates = [n for n in self.dag.nodes if len(n.parents) == 1]
        if not candidates:
            raise GenerationError("No unary nodes in DAG; retry.")
        lift_node = sample_from(candidates)
        lift_idx  = self.dag.nodes.index(lift_node)

        # 4. Decide all nodes in topological order; replace lift_node's op
        arr_col    = None
        v_col      = None

        for node in self.dag.nodes:
            if node is lift_node:
                parent_name = node.parents[0].name
                # Find array column of required element type in the parent
                arr_cols = self.ctx.get_all_referencable_columns(
                    [parent_name], required_types=[req]
                )
                if not arr_cols:
                    raise GenerationError(
                        f"HOERewriteV2: no {req} column in lift_node parent {parent_name!r}"
                    )
                arr_col = sample_from(arr_cols)
                v_col   = _result_col(pair.result_kind, elem_type)

                # Set lift_node schema: parent cols with arr_col renamed to _arr, plus _v
                parent_table = self.ctx.table_shape[parent_name]
                new_cols = [
                    _dc_replace(c, name='_arr') if c.name == arr_col.name else c
                    for c in parent_table.columns
                ] + [v_col]
                self.ctx.table_shape[node.name] = Table(columns=new_cols)

            elif len(node.parents) == 0:
                self._decide_source_node(node)
            elif len(node.parents) == 1:
                self._decide_unary_node(node)
            else:
                self._decide_binary_node(node)

        # 5. Emit code regions
        def _emit_region(nodes):
            lines = []
            for n in nodes:
                lines.append(f"{n.name} = {n.op.emit_code()}")
                ncols = len(n.op.output_shape.columns)
                lines.append(
                    f"assert len({n.name}.columns) == {ncols}, "
                    f"f'Expected {ncols} columns, got {{len({n.name}.columns)}}'"
                )
            return lines

        pre_lines  = _emit_region(self.dag.nodes[:lift_idx])
        post_lines = _emit_region(self.dag.nodes[lift_idx + 1:])

        parent_name   = lift_node.parents[0].name
        lift_name     = lift_node.name
        ncols_lift    = len(self.ctx.table_shape[lift_name].columns)
        lift_assert   = (
            f"assert len({lift_name}.columns) == {ncols_lift}, "
            f"f'Expected {ncols_lift} columns, got {{len({lift_name}.columns)}}'"
        )

        lhs_expr = pair.emit_lhs()
        rhs_expr = pair.emit_rhs()

        def _lift_line(expr):
            return (
                f"{lift_name} = {parent_name}"
                f".withColumnRenamed('{arr_col.name}', '_arr')"
                f".withColumn('_v', {expr})"
            )

        sink_name = self.dag.nodes[-1].name
        ret_expr  = f"{sink_name}.collect()" if mode == 'listing' else f"{sink_name}.count()"

        indented_pre  = ["    " + ln for ln in pre_lines]
        indented_post = ["    " + ln for ln in post_lines]

        parts = [self.emit_startup_code(), ""]

        for qname, expr in [("_run_q1", lhs_expr), ("_run_q2", rhs_expr)]:
            parts.append(f"def {qname}():")
            parts.extend(indented_pre)
            parts.append(f"    {_lift_line(expr)}")
            parts.append(f"    {lift_assert}")
            parts.extend(indented_post)
            parts.append(f"    return {ret_expr}")
            parts.append("")

        if mode == 'listing':
            parts += [
                "from pbt.util import compare_collected",
                "_cq1 = _run_q1()",
                "_cq2 = _run_q2()",
                "print(f'_cq1: {len(_cq1)} rows, _cq2: {len(_cq2)} rows')",
                "_ok, _msg = compare_collected(_cq1, _cq2)",
                f'assert _ok, f"HOERewriteV2 ({pair_name!r}) violated: {{_msg}}"',
            ]
        else:
            parts += [
                "_cq1 = _run_q1()",
                "_cq2 = _run_q2()",
                "print(f'_cq1: {_cq1}, _cq2: {_cq2}')",
                f"assert _cq1 == _cq2, f\"HOERewriteV2 ({pair_name!r}) violated: {{_cq1}} != {{_cq2}}\"",
            ]

        return "\n".join(parts)
