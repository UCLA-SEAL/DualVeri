"""
UDFRewriteProgram — UDF Counterpart Equivalence Rewrite property-based test program (P2).

Property:
    Pick a random unary intermediate node in the DAG as the "rewrite node".
    Replace that node's op with either:
      - 'filter':     parent.filter(PairedExpr)      [bool PairedExprs only]
      - 'withColumn': parent.withColumn('_v', PairedExpr)

    Q1 uses the Python UDF form of PairedExpr at the rewrite node.
    Q2 uses the native PySpark form of PairedExpr at the rewrite node.
    All other nodes are identical in both queries.
    => Q1_sink == Q2_sink

Hard isolation: each query function contains the complete base program body.

Usage:
    code = UDFRewriteProgram().get_test()
    code = UDFRewriteProgram().get_test(p='NumericGreaterThan', use_special=False)
    code = UDFRewriteProgram().get_test(p='StringUpper')
"""

from dataclasses import dataclass, replace as _dc_replace
from typing import List, Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.shape import Table
from pbt.Spark.UDFRewrite.PairedExpr import (
    PairedExpr,
    PRED_REGISTRY,
    BOOL_PRED_NAMES,
    ALL_PRED_NAMES,
)
from generator.util import sample_from
from error.Error import GenerationError


# ── UDFRewriteProgram ──────────────────────────────────────────────────────────

@dataclass
class UDFRewriteProgram(Program):
    """Program subclass that generates a complete UDF Rewrite (P2) property-based test."""

    def _make_paired_expr(self, p: Optional[str], parent_name: str,
                          expr_class: Optional[type] = None):
        """Pick a PairedExpr, decide its parameters, and auto-detect used_in."""
        if expr_class is not None:
            paired = expr_class().decide_parameters(ctx=self.ctx, from_tables=[parent_name])
            is_bool = getattr(expr_class, 'is_bool', False)
        else:
            if p is None:
                name = sample_from(ALL_PRED_NAMES)
            elif p in PRED_REGISTRY:
                name = p
            else:
                raise GenerationError(
                    f"Unknown PairedExpr '{p}'. "
                    f"Available: {ALL_PRED_NAMES}"
                )
            cls    = PRED_REGISTRY[name]
            paired = cls().decide_parameters(ctx=self.ctx, from_tables=[parent_name])
            is_bool = name in BOOL_PRED_NAMES

        if is_bool:
            used_in = sample_from(['filter', 'withColumn'])
        else:
            used_in = 'withColumn'

        return paired, used_in

    def get_test(
        self,
        p: Optional[str] = None,
        use_special: bool = True,
        dag_depth: int = 4,
        mode: str = 'count',
        expr_class: Optional[type] = None,
    ) -> str:
        """Generate a complete UDF Rewrite test as an executable Python string."""
        self.ctx.allow_nan  = use_special
        self.ctx.allow_inf  = use_special
        self.ctx.allow_null = use_special

        self.dag = BinaryTreeDAGGen(depth=dag_depth).sample_dag()

        sink = self.dag.nodes[-1]
        candidates = [n for n in self.dag.nodes if len(n.parents) == 1]
        if not candidates:
            raise GenerationError(
                "No intermediate unary nodes in this DAG; retry for a different shape."
            )
        lift_node = sample_from(candidates)
        lift_idx  = self.dag.nodes.index(lift_node)

        paired  = None
        used_in = None
        for node in self.dag.nodes:
            if node is lift_node:
                parent_name     = node.parents[0].name
                paired, used_in = self._make_paired_expr(p, parent_name, expr_class=expr_class)

                if used_in == 'filter':
                    self.ctx.table_shape[node.name] = (
                        self.ctx.table_shape[parent_name].copy()
                    )
                else:
                    parent_table = self.ctx.table_shape[parent_name]
                    new_col = _dc_replace(paired.shape, name='_v')
                    self.ctx.table_shape[node.name] = Table(
                        columns=parent_table.columns + [new_col]
                    )
            elif len(node.parents) == 0:
                self._decide_source_node(node)
            elif len(node.parents) == 1:
                self._decide_unary_node(node)
            else:
                self._decide_binary_node(node)

        def _emit_region(nodes):
            lines = []
            for n in nodes:
                node_code = n.op.emit_code()
                lines.append(f"{n.name} = {node_code}")
                ncols = len(n.op.output_shape.columns)
                lines.append(
                    f"assert len({n.name}.columns) == {ncols}, "
                    f"f'Expected {ncols} columns, got {{len({n.name}.columns)}}'"
                )
            return lines

        pre_lines  = _emit_region(self.dag.nodes[:lift_idx])
        post_lines = _emit_region(self.dag.nodes[lift_idx + 1:])

        parent_name = lift_node.parents[0].name
        lift_name   = lift_node.name
        udf_code    = paired.emit_python_udf()
        ps_code     = paired.emit_pyspark_expr()

        if used_in == 'filter':
            lift_udf_line = f"{lift_name} = {parent_name}.filter({udf_code})"
            lift_ps_line  = f"{lift_name} = {parent_name}.filter({ps_code})"
            ncols_lift    = len(self.ctx.table_shape[parent_name].columns)
        else:
            lift_udf_line = (
                f"{lift_name} = {parent_name}.withColumn('_v', {udf_code})"
            )
            lift_ps_line  = (
                f"{lift_name} = {parent_name}.withColumn('_v', {ps_code})"
            )
            ncols_lift = len(self.ctx.table_shape[lift_name].columns)

        lift_assert = (
            f"assert len({lift_name}.columns) == {ncols_lift}, "
            f"f'Expected {ncols_lift} columns, got {{len({lift_name}.columns)}}'"
        )

        sink_name     = sink.name
        indented_pre  = ["    " + ln for ln in pre_lines]
        indented_post = ["    " + ln for ln in post_lines]

        parts = [self.emit_startup_code(), ""]

        ret_expr = f"{sink_name}.collect()" if mode == 'listing' else f"{sink_name}.count()"

        parts.append("def _run_q1():")
        parts.extend(indented_pre)
        parts.append(f"    {lift_udf_line}")
        parts.append(f"    {lift_assert}")
        parts.extend(indented_post)
        parts.append(f"    return {ret_expr}")
        parts.append("")

        parts.append("def _run_q2():")
        parts.extend(indented_pre)
        parts.append(f"    {lift_ps_line}")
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
                "assert _ok, f'UDFRewrite violated: {_msg}'",
            ]
        else:
            parts += [
                "_cq1 = _run_q1()",
                "_cq2 = _run_q2()",
                "print(f'_cq1: {_cq1}, _cq2: {_cq2}')",
                "assert _cq1 == _cq2, ("
                "f'UDFRewrite violated: udf={_cq1} != pyspark={_cq2}')",
            ]

        return "\n".join(parts)


if __name__ == "__main__":
    print(UDFRewriteProgram().get_test())
    print("---")
    print(UDFRewriteProgram().get_test(use_special=False))
