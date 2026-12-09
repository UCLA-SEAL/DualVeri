"""
ops — 12 concrete OperatorSpec implementations for P7/P8.

Unary  (is_binary=False): filter, withColumn, repartition, distinct, orderBy
Binary (is_binary=True):  union, crossJoin, leftSemi, leftOuter, leftAnti,
                          innerJoin, rightOuter

crossJoin has supports_listing=False (Cartesian product too large to collect).
All others support both count and listing mode.
"""

from typing import List

from generator.expr.factory import ExprFactory
from generator.util import sample_from
from error.Error import GenerationError
from pbt.Spark.OpRel.OpSpec import OperatorSpec, _register

_EXPR_TYPES      = ['int', 'float', 'double', 'string', 'bool']
_SAFE_SORT_TYPES = ['int', 'string', 'bool']


# ── Unary: filter ─────────────────────────────────────────────────────────────

@_register
class FilterSpec(OperatorSpec):
    """filter(pred): result is a subset — count(result) <= count(input)"""
    op_name = "filter"

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        pred = ExprFactory(['bool']).get_expr(ctx=ctx, from_tables=[sink_name])
        self._pred_code = pred.emit_code()
        return self

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            f"_pred = {self._pred_code}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.count()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.filter(_pred).count()",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert _r <= _q, f'OpRel filter count violated: {_r} > {_q}'",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pred = {self._pred_code}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.filter(_pred).collect()",
            "",
            "from pbt.util import compare_subset_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) <= len(_q), ("
            "f'OpRel filter listing violated: count {len(_r)} > {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'OpRel filter listing violated: {_msg}'",
        ]


# ── Unary: withColumn ─────────────────────────────────────────────────────────

@_register
class WithColumnSpec(OperatorSpec):
    """withColumn(col, expr): preserves row count and all other columns"""
    op_name = "withColumn"

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        cols = ctx.get_all_referencable_columns([sink_name], required_types=_EXPR_TYPES)
        if not cols:
            raise GenerationError("OpRel withColumn: no simple-type column in sink")
        col = sample_from(cols)
        self._col_name = col.name
        expr = ExprFactory([col.type_signature]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._expr_code = expr.emit_code()
        return self

    def emit_count_check(self, sink, indented, q2_expr=""):
        col, expr = self._col_name, self._expr_code
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.count()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.withColumn('{col}', {expr}).count()",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert _q == _r, f'OpRel withColumn count violated: {_q} != {_r}'",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        col, expr = self._col_name, self._expr_code
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.drop('{col}').collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.withColumn('{col}', {expr}).drop('{col}').collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_q) == len(_r), ("
            "f'OpRel withColumn listing violated: count {len(_q)} vs {len(_r)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'OpRel withColumn listing violated: {_msg}'",
        ]


# ── Unary: repartition ───────────────────────────────────────────────────────

@_register
class RepartitionSpec(OperatorSpec):
    """repartition(n): preserves all rows — count and bag are identical"""
    op_name = "repartition"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.count()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.repartition(3).count()",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert _q == _r, f'OpRel repartition count violated: {_q} != {_r}'",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.repartition(3).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'OpRel repartition listing violated: {_msg}'",
        ]


# ── Unary: distinct ───────────────────────────────────────────────────────────

@_register
class DistinctSpec(OperatorSpec):
    """distinct(): result is a subset — count(distinct) <= count(input)"""
    op_name = "distinct"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.count()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.distinct().count()",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert _r <= _q, f'OpRel distinct count violated: {_r} > {_q}'",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.distinct().collect()",
            "",
            "from pbt.util import compare_subset_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) <= len(_q), ("
            "f'OpRel distinct listing violated: count {len(_r)} > {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'OpRel distinct listing violated: {_msg}'",
        ]


# ── Unary: orderBy ────────────────────────────────────────────────────────────

@_register
class OrderBySpec(OperatorSpec):
    """orderBy(key): preserves all rows — count and bag are identical"""
    op_name = "orderBy"

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        cols = ctx.get_all_referencable_columns([sink_name], required_types=_SAFE_SORT_TYPES)
        if not cols:
            raise GenerationError(
                "OpRel orderBy: no int/string/bool column available as sort key")
        self._key = sample_from(cols).name
        return self

    def emit_count_check(self, sink, indented, q2_expr=""):
        key = self._key
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.count()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.orderBy(F.col('{key}')).count()",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert _q == _r, f'OpRel orderBy count violated: {_q} != {_r}'",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        key = self._key
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.orderBy(F.col('{key}')).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'OpRel orderBy listing violated: {_msg}'",
        ]


# ── Binary: union ─────────────────────────────────────────────────────────────

@_register
class UnionSpec(OperatorSpec):
    """union(q1, q2): count(result) == count(q1) + count(q2)"""
    op_name = "union"
    is_binary = True

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            "def _make_q1():",
            *indented,
            f"    return {sink}",
            "",
            f"def _make_q2():",
            f"    return {q2_expr}",
            "",
            "_q1c = _make_q1().count()",
            "_q2c = _make_q2().count()",
            "_rc  = _make_q1().union(_make_q2()).count()",
            "assert _rc == _q1c + _q2c, ("
            "f'OpRel union count violated: {_rc} != {_q1c}+{_q2c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _make_q1():",
            *indented,
            f"    return {sink}",
            "",
            f"def _make_q2():",
            f"    return {q2_expr}",
            "",
            "from pbt.util import compare_collected",
            "_q1 = list(_make_q1().collect())",
            "_q2 = list(_make_q2().collect())",
            "_r  = list(_make_q1().union(_make_q2()).collect())",
            "assert len(_r) == len(_q1) + len(_q2), ("
            "f'OpRel union listing violated: count {len(_r)} != {len(_q1)}+{len(_q2)}')",
            "_ok, _msg = compare_collected(_r, _q1 + _q2)",
            "assert _ok, f'OpRel union listing violated: {_msg}'",
        ]


# ── Binary: crossJoin ─────────────────────────────────────────────────────────

@_register
class CrossJoinSpec(OperatorSpec):
    """crossJoin(q1, q2): count(result) == count(q1) * count(q2)"""
    op_name = "crossJoin"
    is_binary = True
    supports_listing = False   # Cartesian product too large to collect

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            "def _make_q1():",
            *indented,
            f"    return {sink}",
            "",
            f"def _make_q2():",
            f"    return {q2_expr}",
            "",
            "_q1c = _make_q1().count()",
            "_q2c = _make_q2().count()",
            "_rc  = _make_q1().crossJoin(_make_q2()).count()",
            "assert _rc == _q1c * _q2c, ("
            "f'OpRel crossJoin violated: {_rc} != {_q1c}*{_q2c}')",
        ]


# ── Binary joins helper ───────────────────────────────────────────────────────

class _JoinSpecBase(OperatorSpec):
    is_binary = True
    _pyspark_how: str = ""

    def decide_parameters(self, ctx=None, sink_name="", dag_nodes=None, **kwargs):
        cols = ctx.get_all_referencable_columns([sink_name])
        if not cols:
            raise GenerationError(
                f"OpRel {self.op_name}: no referencable column in sink schema")
        key_col = sample_from(cols)
        self._key = key_col.name

        if dag_nodes is not None:
            sink_shape = dag_nodes[-1].op.output_shape
            col_names = [c.name for c in sink_shape.columns if c.name is not None]
            self._renamed = [c if c == self._key else c + '_r' for c in col_names]
        else:
            self._renamed = []
        return self

    def _make_q1_q2_lines(self, sink, indented, q2_expr):
        return [
            "def _make_q1():",
            *indented,
            f"    return {sink}",
            "",
            f"def _make_q2():",
            f"    return {q2_expr}",
            "",
        ]

    def _run_r_line(self, mode):
        how = self._pyspark_how
        key = self._key
        renamed = repr(self._renamed)
        if mode == 'listing' and self.op_name in ('leftSemi', 'leftAnti', 'leftOuter'):
            return (
                f"    return _q1.join(_q2, on='{key}', how='{how}')"
                f".select(*_q1.columns).collect()"
            )
        return f"    return _q1.join(_q2, on='{key}', how='{how}').count()"

    def _run_r_setup(self, mode):
        renamed = repr(self._renamed)
        lines = [
            "def _run_r():",
            "    _q1 = _make_q1()",
            f"    _q2 = _make_q2().toDF(*{renamed})",
            self._run_r_line(mode),
            "",
        ]
        return lines


# ── Binary: leftSemi ─────────────────────────────────────────────────────────

@_register
class LeftSemiSpec(_JoinSpecBase):
    """leftSemi join: result is a subset of Q1 — count(result) <= count(Q1)"""
    op_name = "leftSemi"
    _pyspark_how = "left_semi"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('count'),
            "_q1c = _make_q1().count()",
            "_rc  = _run_r()",
            "assert _rc <= _q1c, ("
            "f'OpRel leftSemi count violated: {_rc} > {_q1c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('listing'),
            "from pbt.util import compare_subset_collected",
            "_q1 = list(_make_q1().collect())",
            "_r  = list(_run_r())",
            "assert len(_r) <= len(_q1), ("
            "f'OpRel leftSemi listing violated: count {len(_r)} > {len(_q1)}')",
            "_ok, _msg = compare_subset_collected(_r, _q1)",
            "assert _ok, f'OpRel leftSemi listing violated: {_msg}'",
        ]


# ── Binary: leftOuter ────────────────────────────────────────────────────────

@_register
class LeftOuterSpec(_JoinSpecBase):
    """leftOuter join: all Q1 rows preserved — count(result) >= count(Q1)"""
    op_name = "leftOuter"
    _pyspark_how = "left"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('count'),
            "_q1c = _make_q1().count()",
            "_rc  = _run_r()",
            "assert _rc >= _q1c, ("
            "f'OpRel leftOuter count violated: {_rc} < {_q1c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('listing'),
            "from pbt.util import compare_subset_collected",
            "_q1 = list(_make_q1().collect())",
            "_r  = list(_run_r())",
            "assert len(_r) >= len(_q1), ("
            "f'OpRel leftOuter listing violated: result has fewer rows than Q1')",
            "_ok, _msg = compare_subset_collected(_q1, _r)",
            "assert _ok, f'OpRel leftOuter listing violated: Q1 not subset of R: {_msg}'",
        ]


# ── Binary: leftAnti ─────────────────────────────────────────────────────────

@_register
class LeftAntiSpec(_JoinSpecBase):
    """leftAnti join: result is a subset of Q1 — count(result) <= count(Q1)"""
    op_name = "leftAnti"
    _pyspark_how = "left_anti"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('count'),
            "_q1c = _make_q1().count()",
            "_rc  = _run_r()",
            "assert _rc <= _q1c, ("
            "f'OpRel leftAnti count violated: {_rc} > {_q1c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('listing'),
            "from pbt.util import compare_subset_collected",
            "_q1 = list(_make_q1().collect())",
            "_r  = list(_run_r())",
            "assert len(_r) <= len(_q1), ("
            "f'OpRel leftAnti listing violated: count {len(_r)} > {len(_q1)}')",
            "_ok, _msg = compare_subset_collected(_r, _q1)",
            "assert _ok, f'OpRel leftAnti listing violated: {_msg}'",
        ]


# ── Binary: innerJoin ────────────────────────────────────────────────────────

@_register
class InnerJoinSpec(_JoinSpecBase):
    """innerJoin: count(result) <= count(Q1) * count(Q2)"""
    op_name = "innerJoin"
    _pyspark_how = "inner"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('count'),
            "_q1c = _make_q1().count()",
            "_q2c = _make_q2().count()",
            "_rc  = _run_r()",
            "assert _rc <= _q1c * _q2c, ("
            "f'OpRel innerJoin violated: {_rc} > {_q1c}*{_q2c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return self.emit_count_check(sink, indented, q2_expr)


# ── Binary: rightOuter ───────────────────────────────────────────────────────

@_register
class RightOuterSpec(_JoinSpecBase):
    """rightOuter join: count(result) >= count(Q2)"""
    op_name = "rightOuter"
    _pyspark_how = "right"

    def emit_count_check(self, sink, indented, q2_expr=""):
        return [
            *self._make_q1_q2_lines(sink, indented, q2_expr),
            *self._run_r_setup('count'),
            "_q2c = _make_q2().count()",
            "_rc  = _run_r()",
            "assert _rc >= _q2c, ("
            "f'OpRel rightOuter violated: {_rc} < {_q2c}')",
        ]

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return self.emit_count_check(sink, indented, q2_expr)


# ── Populate name lists ───────────────────────────────────────────────────────

import pbt.Spark.OpRel.OpSpec as _opspec_mod
_opspec_mod.ALL_OP_NAMES     = list(_opspec_mod.CARD_REGISTRY.keys())
_opspec_mod.ALL_BAG_OP_NAMES = list(_opspec_mod.BAG_REGISTRY.keys())
