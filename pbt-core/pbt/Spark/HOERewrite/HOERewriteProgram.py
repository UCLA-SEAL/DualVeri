"""
HOERewriteProgram — Higher-Order Expression Equivalence Rewrite oracle (P1).

Property:
    For each HOE rewrite pair (lhs, rhs) over an array column '_arr':
        df.withColumn('_arr', F.array(c1, c2, ...))
            .withColumn('_lhs', lhs_expr)
            .collect()
        ==
        df.withColumn('_arr', F.array(c1, c2, ...))
            .withColumn('_rhs', rhs_expr)
            .collect()

The two queries use the same base DAG, the same array construction, and differ
only in which expression (lhs or rhs) is added as a column. Equivalence is
checked via compare_collected.

Array column: constructed from columns of the pair's declared element_type in
the sink using F.array(...).  element_type='any' picks a random primitive type.
HOE functions require PySpark >= 3.1 — tests auto-skip on older versions.

Usage:
    code = HOERewriteProgram().get_test()
    code = HOERewriteProgram().get_test(p='ExistsVsFilterSize', use_special=False)
"""

from dataclasses import dataclass
from typing import List, Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.util import sample_from, sample_int
from error.Error import GenerationError, UnsupportedVersionError
from pbt.Spark.HOERewrite.HOEPair import make_pair, ALL_PAIR_NAMES, HOEPair


_MIN_ARR_ELEMS = 2   # minimum source columns to build _arr
_MAX_ARR_ELEMS = 4   # maximum array length

_ANY_PRIMITIVE_TYPES = ['int', 'float', 'double', 'string', 'bool']


@dataclass
class HOERewriteProgram(Program):
    """Program subclass that generates a complete HOERewrite (P1) property-based test."""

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
        """Generate a complete HOERewrite test as an executable Python string.

        Args:
            p:           HOE pair name (see ALL_PAIR_NAMES) or None for random.
            use_special: Allow NaN/Inf/null in generated data.
            dag_depth:   Depth of the base DAG (2–4 recommended).
            mode:        'listing' — compare collected rows (recommended for arrays)
                         'count'   — compare row counts (less precise for array results)
            pair_class:  Optional HOEPair subclass; bypasses the registry when provided.

        Returns:
            Complete Python code ready to be exec'd or written to a file.

        Raises:
            UnsupportedVersionError: if PySpark < 3.1 (HOE functions unavailable).
            GenerationError: if not enough columns of the required element type.
        """
        # Version check: HOE functions require PySpark >= 3.1
        def _parse(v):
            parts = tuple(int(x) for x in v.split('.'))
            return parts + (0,) * (3 - len(parts))
        if _parse(self.ctx.pyspark_version) < (3, 1, 0):
            raise UnsupportedVersionError(
                "HOERewrite", self._hoe_version, self.ctx.pyspark_version
            )

        self.ctx.allow_nan  = use_special
        self.ctx.allow_inf  = use_special
        self.ctx.allow_null = use_special

        # 1. Generate base DAG
        self.decide_parameters(dag_gen=BinaryTreeDAGGen(depth=dag_depth))
        sink_name = self.dag.nodes[-1].name

        # 2. Pick HOE pair first so we know which element_type is needed
        # (pair_class / p selection moved before array construction)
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
            raise GenerationError(
                f"Unknown HOE pair '{p}'. Available: {ALL_PAIR_NAMES}"
            )

        # 3. Resolve element type: 'any' → random primitive
        elem_type = getattr(pair, 'element_type', 'int')
        if elem_type == 'any':
            elem_type = sample_from(_ANY_PRIMITIVE_TYPES)

        # 4. Find columns of the required element type for array construction
        elem_cols = self.ctx.get_all_referencable_columns(
            [sink_name], required_types=[elem_type]
        )
        if len(elem_cols) < _MIN_ARR_ELEMS:
            raise GenerationError(
                f"HOERewrite: need at least {_MIN_ARR_ELEMS} '{elem_type}' columns "
                f"in sink, got {len(elem_cols)}"
            )

        arr_size = sample_int(_MIN_ARR_ELEMS, min(_MAX_ARR_ELEMS, len(elem_cols)))
        chosen   = elem_cols[:arr_size]
        arr_expr = "F.array(" + ", ".join(f"F.col('{c.name}')" for c in chosen) + ")"

        lhs_expr = pair.emit_lhs()
        rhs_expr = pair.emit_rhs()

        # 6. Build body lines
        body_lines = self.emit_body_lines()
        indented   = ["    " + line for line in body_lines]

        # 7. Emit code
        parts = [self.emit_startup_code(), ""]

        # Q1: build _arr, then add _v = lhs_expr
        parts.append("def _run_q1():")
        parts.extend(indented)
        parts.append(f"    _df = {sink_name}.withColumn('_arr', {arr_expr})")
        parts.append(f"    return _df.withColumn('_v', {lhs_expr}).collect()")
        parts.append("")

        # Q2: build _arr, then add _v = rhs_expr
        parts.append("def _run_q2():")
        parts.extend(indented)
        parts.append(f"    _df = {sink_name}.withColumn('_arr', {arr_expr})")
        parts.append(f"    return _df.withColumn('_v', {rhs_expr}).collect()")
        parts.append("")

        # Assertion
        if mode == 'listing':
            parts += [
                "from pbt.util import compare_collected",
                "_cq1 = _run_q1()",
                "_cq2 = _run_q2()",
                "print(f'_cq1: {len(_cq1)} rows, _cq2: {len(_cq2)} rows')",
                "_ok, _msg = compare_collected(_cq1, _cq2)",
                f'assert _ok, f"HOERewrite ({pair_name!r}) violated: {{_msg}}"',
            ]
        else:
            parts += [
                "_cq1 = _run_q1()",
                "_cq2 = _run_q2()",
                "print(f'_cq1: {len(_cq1)} rows, _cq2: {len(_cq2)} rows')",
                "assert len(_cq1) == len(_cq2), ("
                f"f'HOERewrite ({pair_name!r}) violated: count {{len(_cq1)}} != {{len(_cq2)}}')",
            ]

        return "\n".join(parts)


if __name__ == "__main__":
    import random
    random.seed(42)
    from pbt.Spark.HOERewrite.HOEPair import ALL_PAIR_NAMES
    for name in ALL_PAIR_NAMES:
        try:
            code = HOERewriteProgram().get_test(p=name)
            print(f"{name}: {len(code)} chars  OK")
        except Exception as e:
            print(f"{name}: ERROR {e}")
