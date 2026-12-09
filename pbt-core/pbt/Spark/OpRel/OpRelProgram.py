"""
OpRelProgram — Operator-Parameterized Cardinality and Bag Relations oracle (P7/P8).

P7 (CardRel, mode='count'): For each operator op, its cardinality relation must hold.
P8 (BagRel, mode='listing'): For each operator op, its bag/multiset relation must hold.

Operators:
    Unary:  filter, withColumn, repartition, distinct, orderBy
    Binary: union, crossJoin, leftSemi, leftOuter, leftAnti, innerJoin, rightOuter

Binary ops use two DataFrames with the same schema but different literal data.

Usage:
    code = OpRelProgram().get_test(op='filter', dag_depth=2, mode='count')
"""

from dataclasses import dataclass
from typing import Optional

from generator.program.program import Program
from generator.DAG.DAG import BinaryTreeDAGGen
from generator.expr.factory import ExprFactory
from generator.data.data import Data
from generator.util import sample_from
from error.Error import GenerationError


_UNARY_OPS  = ('filter', 'withColumn', 'repartition', 'distinct', 'orderBy')
_BINARY_OPS = ('union', 'crossJoin', 'leftSemi', 'leftOuter', 'leftAnti',
               'innerJoin', 'rightOuter')
_ALL_OPS    = _UNARY_OPS + _BINARY_OPS

_EXPR_TYPES      = ['int', 'float', 'double', 'string', 'bool']
_SAFE_SORT_TYPES = ['int', 'string', 'bool']  # no float/double (NaN non-deterministic)


@dataclass
class OpRelProgram(Program):
    """Generates OpRel (P7/P8) property tests for a single PySpark operator."""

    # ── Column selection helpers ───────────────────────────────────────────────

    def _pick_simple_column(self, sink_name):
        cols = self.ctx.get_all_referencable_columns([sink_name],
                                                      required_types=_EXPR_TYPES)
        return sample_from(cols) if cols else None

    def _pick_safe_sort_column(self, sink_name):
        cols = self.ctx.get_all_referencable_columns([sink_name],
                                                      required_types=_SAFE_SORT_TYPES)
        return sample_from(cols) if cols else None

    def _pick_any_column(self, sink_name):
        cols = self.ctx.get_all_referencable_columns([sink_name])
        return sample_from(cols) if cols else None

    # ── Q2 generator for binary ops ───────────────────────────────────────────

    def _make_q2_expr(self):
        sink_shape = self.dag.nodes[-1].op.output_shape
        new_data = Data(table=sink_shape).decide_parameters(ctx=self.ctx)
        return (f"spark_session.createDataFrame("
                f"data={new_data.emit_data_code()}, "
                f"schema={sink_shape.emit_schema_code()})")

    # ── Shared emitters ───────────────────────────────────────────────────────

    def _emit_functions(self, parts, fn_returns, indented):
        for fn_name, ret_expr in fn_returns:
            parts.append(f"def {fn_name}():")
            parts.extend(indented)
            parts.append(f"    return {ret_expr}")
            parts.append("")

    def _emit_make_q1_q2(self, parts, indented, sink_name, q2_expr):
        parts.append("def _make_q1():")
        parts.extend(indented)
        parts.append(f"    return {sink_name}")
        parts.append("")
        parts.append("def _make_q2():")
        parts.append(f"    return {q2_expr}")
        parts.append("")

    # ── Unary op builders ─────────────────────────────────────────────────────

    def _build_filter(self, mode, sink_name, indented, parts):
        pred = ExprFactory(['bool']).get_expr(ctx=self.ctx, from_tables=[sink_name])
        parts.append(f"_pred = {pred.emit_code()}")
        parts.append("")

        if mode == 'listing':
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.collect()"),
                ("_run_r", f"{sink_name}.filter(_pred).collect()"),
            ], indented)
            parts += [
                "from pbt.util import compare_subset_collected",
                "_q = _run_q()",
                "_r = _run_r()",
                "assert len(_r) <= len(_q), ("
                "f'OpRel filter listing violated: count {len(_r)} > {len(_q)}')",
                "_ok, _msg = compare_subset_collected(_r, _q)",
                "assert _ok, f'OpRel filter listing violated: {_msg}'",
            ]
        else:
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.count()"),
                ("_run_r", f"{sink_name}.filter(_pred).count()"),
            ], indented)
            parts += [
                "_q = _run_q()",
                "_r = _run_r()",
                "assert _r <= _q, f'OpRel filter count violated: {_r} > {_q}'",
            ]
        return "\n".join(parts)

    def _build_withColumn(self, mode, sink_name, indented, parts):
        col = self._pick_simple_column(sink_name)
        if col is None:
            raise GenerationError("OpRel withColumn: no simple-type column in sink")
        col_name = col.name
        expr = ExprFactory([col.type_signature]).get_expr(
            ctx=self.ctx, from_tables=[sink_name])
        expr_code = expr.emit_code()

        if mode == 'listing':
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.drop('{col_name}').collect()"),
                ("_run_r", f"{sink_name}.withColumn('{col_name}', {expr_code}).drop('{col_name}').collect()"),
            ], indented)
            parts += [
                "from pbt.util import compare_collected",
                "_q = _run_q()",
                "_r = _run_r()",
                "assert len(_q) == len(_r), ("
                "f'OpRel withColumn listing violated: count {len(_q)} vs {len(_r)}')",
                "_ok, _msg = compare_collected(_q, _r)",
                "assert _ok, f'OpRel withColumn listing violated: {_msg}'",
            ]
        else:
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.count()"),
                ("_run_r", f"{sink_name}.withColumn('{col_name}', {expr_code}).count()"),
            ], indented)
            parts += [
                "_q = _run_q()",
                "_r = _run_r()",
                "assert _q == _r, f'OpRel withColumn count violated: {_q} != {_r}'",
            ]
        return "\n".join(parts)

    def _build_repartition(self, mode, sink_name, indented, parts):
        if mode == 'listing':
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.collect()"),
                ("_run_r", f"{sink_name}.repartition(3).collect()"),
            ], indented)
            parts += [
                "from pbt.util import compare_collected",
                "_q = _run_q()",
                "_r = _run_r()",
                "_ok, _msg = compare_collected(_q, _r)",
                "assert _ok, f'OpRel repartition listing violated: {_msg}'",
            ]
        else:
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.count()"),
                ("_run_r", f"{sink_name}.repartition(3).count()"),
            ], indented)
            parts += [
                "_q = _run_q()",
                "_r = _run_r()",
                "assert _q == _r, f'OpRel repartition count violated: {_q} != {_r}'",
            ]
        return "\n".join(parts)

    def _build_distinct(self, mode, sink_name, indented, parts):
        if mode == 'listing':
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.collect()"),
                ("_run_r", f"{sink_name}.distinct().collect()"),
            ], indented)
            parts += [
                "from pbt.util import compare_subset_collected",
                "_q = _run_q()",
                "_r = _run_r()",
                "assert len(_r) <= len(_q), ("
                "f'OpRel distinct listing violated: count {len(_r)} > {len(_q)}')",
                "_ok, _msg = compare_subset_collected(_r, _q)",
                "assert _ok, f'OpRel distinct listing violated: {_msg}'",
            ]
        else:
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.count()"),
                ("_run_r", f"{sink_name}.distinct().count()"),
            ], indented)
            parts += [
                "_q = _run_q()",
                "_r = _run_r()",
                "assert _r <= _q, f'OpRel distinct count violated: {_r} > {_q}'",
            ]
        return "\n".join(parts)

    def _build_orderBy(self, mode, sink_name, indented, parts):
        key_col = self._pick_safe_sort_column(sink_name)
        if key_col is None:
            raise GenerationError(
                "OpRel orderBy: no int/string/bool column available as sort key")
        key = key_col.name

        if mode == 'listing':
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.collect()"),
                ("_run_r", f"{sink_name}.orderBy(F.col('{key}')).collect()"),
            ], indented)
            parts += [
                "from pbt.util import compare_collected",
                "_q = _run_q()",
                "_r = _run_r()",
                "_ok, _msg = compare_collected(_q, _r)",
                "assert _ok, f'OpRel orderBy listing violated: {_msg}'",
            ]
        else:
            self._emit_functions(parts, [
                ("_run_q", f"{sink_name}.count()"),
                ("_run_r", f"{sink_name}.orderBy(F.col('{key}')).count()"),
            ], indented)
            parts += [
                "_q = _run_q()",
                "_r = _run_r()",
                "assert _q == _r, f'OpRel orderBy count violated: {_q} != {_r}'",
            ]
        return "\n".join(parts)

    # ── Binary op builders ────────────────────────────────────────────────────

    def _build_union(self, mode, sink_name, indented, parts):
        q2_expr = self._make_q2_expr()
        self._emit_make_q1_q2(parts, indented, sink_name, q2_expr)

        if mode == 'listing':
            parts += [
                "from pbt.util import compare_collected",
                "_q1 = list(_make_q1().collect())",
                "_q2 = list(_make_q2().collect())",
                "_r  = list(_make_q1().union(_make_q2()).collect())",
                "assert len(_r) == len(_q1) + len(_q2), ("
                "f'OpRel union listing violated: count {len(_r)} != {len(_q1)}+{len(_q2)}')",
                "_ok, _msg = compare_collected(_r, _q1 + _q2)",
                "assert _ok, f'OpRel union listing violated: {_msg}'",
            ]
        else:
            parts += [
                "_q1c = _make_q1().count()",
                "_q2c = _make_q2().count()",
                "_rc  = _make_q1().union(_make_q2()).count()",
                "assert _rc == _q1c + _q2c, ("
                "f'OpRel union count violated: {_rc} != {_q1c}+{_q2c}')",
            ]
        return "\n".join(parts)

    def _build_crossJoin(self, mode, sink_name, indented, parts):
        q2_expr = self._make_q2_expr()
        self._emit_make_q1_q2(parts, indented, sink_name, q2_expr)
        # Always count-based (Cartesian product too large to collect)
        parts += [
            "_q1c = _make_q1().count()",
            "_q2c = _make_q2().count()",
            "_rc  = _make_q1().crossJoin(_make_q2()).count()",
            "assert _rc == _q1c * _q2c, ("
            "f'OpRel crossJoin violated: {_rc} != {_q1c}*{_q2c}')",
        ]
        return "\n".join(parts)

    def _build_join_op(self, how, mode, sink_name, indented, parts):
        """Builder for leftSemi, leftOuter, leftAnti, innerJoin, rightOuter."""
        key_col = self._pick_any_column(sink_name)
        if key_col is None:
            raise GenerationError(
                f"OpRel {how}: no referencable column in sink schema")
        key = key_col.name

        sink_shape = self.dag.nodes[-1].op.output_shape
        col_names = [c.name for c in sink_shape.columns if c.name is not None]
        renamed   = [c if c == key else c + '_r' for c in col_names]

        q2_expr = self._make_q2_expr()
        self._emit_make_q1_q2(parts, indented, sink_name, q2_expr)

        pyspark_how = {
            'leftSemi':   'left_semi',
            'leftOuter':  'left',
            'leftAnti':   'left_anti',
            'innerJoin':  'inner',
            'rightOuter': 'right',
        }[how]

        parts.append("def _run_r():")
        parts.append(f"    _q1 = _make_q1()")
        parts.append(f"    _q2 = _make_q2().toDF(*{repr(renamed)})")
        if mode == 'listing' and how in ('leftSemi', 'leftAnti', 'leftOuter'):
            parts.append(
                f"    return _q1.join(_q2, on='{key}', how='{pyspark_how}').select(*_q1.columns).collect()"
            )
        else:
            parts.append(
                f"    return _q1.join(_q2, on='{key}', how='{pyspark_how}').count()"
            )
        parts.append("")

        if how in ('leftSemi', 'leftAnti'):
            if mode == 'listing':
                parts += [
                    "from pbt.util import compare_subset_collected",
                    "_q1 = list(_make_q1().collect())",
                    "_r  = list(_run_r())",
                    f"assert len(_r) <= len(_q1), ("
                    f"f'OpRel {how} listing violated: count {{len(_r)}} > {{len(_q1)}}')",
                    "_ok, _msg = compare_subset_collected(_r, _q1)",
                    f"assert _ok, f'OpRel {how} listing violated: {{_msg}}'",
                ]
            else:
                parts += [
                    "_q1c = _make_q1().count()",
                    "_rc  = _run_r()",
                    f"assert _rc <= _q1c, ("
                    f"f'OpRel {how} count violated: {{_rc}} > {{_q1c}}')",
                ]
        elif how == 'leftOuter':
            if mode == 'listing':
                parts += [
                    "from pbt.util import compare_subset_collected",
                    "_q1 = list(_make_q1().collect())",
                    "_r  = list(_run_r())",
                    "assert len(_r) >= len(_q1), ("
                    "f'OpRel leftOuter listing violated: result has fewer rows than Q1')",
                    "_ok, _msg = compare_subset_collected(_q1, _r)",
                    "assert _ok, f'OpRel leftOuter listing violated: Q1 not subset of R: {_msg}'",
                ]
            else:
                parts += [
                    "_q1c = _make_q1().count()",
                    "_rc  = _run_r()",
                    "assert _rc >= _q1c, ("
                    "f'OpRel leftOuter count violated: {_rc} < {_q1c}')",
                ]
        elif how == 'innerJoin':
            parts += [
                "_q1c = _make_q1().count()",
                "_q2c = _make_q2().count()",
                "_rc  = _run_r()",
                "assert _rc <= _q1c * _q2c, ("
                "f'OpRel innerJoin violated: {_rc} > {_q1c}*{_q2c}')",
            ]
        elif how == 'rightOuter':
            parts += [
                "_q2c = _make_q2().count()",
                "_rc  = _run_r()",
                "assert _rc >= _q2c, ("
                "f'OpRel rightOuter violated: {_rc} < {_q2c}')",
            ]
        return "\n".join(parts)

    # ── Entry point ───────────────────────────────────────────────────────────

    def get_test(self, op: Optional[str] = None, dag_depth: int = 2,
                 mode: str = 'count') -> str:
        """Generate a complete OpRel property test.

        Args:
            op:        Operator to test. None → pick at random.
            dag_depth: Depth of the base DAG (2–4).
            mode:      'count'   → P7 (CardRel) checks
                       'listing' → P8 (BagRel) checks
        """
        if op is None:
            op = sample_from(list(_ALL_OPS))
        if op not in _ALL_OPS:
            raise GenerationError(
                f"OpRel: unknown op '{op}'. Choose from {_ALL_OPS}")

        self.decide_parameters(dag_gen=BinaryTreeDAGGen(depth=dag_depth))
        sink_name  = self.dag.nodes[-1].name
        body_lines = self.emit_body_lines()
        indented   = ["    " + line for line in body_lines]

        parts = [self.emit_startup_code()]

        if op == 'filter':
            return self._build_filter(mode, sink_name, indented, parts)
        elif op == 'withColumn':
            return self._build_withColumn(mode, sink_name, indented, parts)
        elif op == 'repartition':
            return self._build_repartition(mode, sink_name, indented, parts)
        elif op == 'distinct':
            return self._build_distinct(mode, sink_name, indented, parts)
        elif op == 'orderBy':
            return self._build_orderBy(mode, sink_name, indented, parts)
        elif op == 'union':
            return self._build_union(mode, sink_name, indented, parts)
        elif op == 'crossJoin':
            return self._build_crossJoin(mode, sink_name, indented, parts)
        elif op in ('leftSemi', 'leftOuter', 'leftAnti', 'innerJoin', 'rightOuter'):
            return self._build_join_op(op, mode, sink_name, indented, parts)
        else:
            raise GenerationError(f"OpRel: unhandled op '{op}'")


if __name__ == "__main__":
    import random
    random.seed(42)
    for op in _ALL_OPS:
        for mode in ('count', 'listing'):
            random.seed(42)
            code = OpRelProgram().get_test(op=op, mode=mode)
            print(f"{op}/{mode}: {len(code)} chars")
