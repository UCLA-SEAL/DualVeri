"""
BetweenExpr — col.between(lo, hi) → bool

Supported column types: int, string, date.

Bound sampling strategy for lo and hi (independently):
  60% — use ExprFactory for the column's type (ColumnRef, literals, functions …)
  40% — use an edge / special-value literal (INT_MIN/MAX, boundary date, …)
        10% of those are cross-type (e.g. string "0" as int bound) to exercise
        PySpark's implicit coercion.

PySpark semantics: col.between(lo, hi)  ≡  (col >= lo) AND (col <= hi).
When lo > hi the expression returns false for all rows — valid, not a crash.
"""
from __future__ import annotations
from typing import List
from generator.program.GenContext import GenContext
from generator.expr.expr import BoolExpr, Expr
from generator.util import sample_from, sample_int, sample_string, sample_date, sample_biased_bool
from error.Error import GenerationError


# ── special value pools (emitted as raw Python literals) ───────────────────────

_INT_EDGE_CODES    = ['-2147483648', '2147483647', '0', '-1', '1']
_INT_CROSS_CODES   = ['"0"', '"-1"', '"-0"', '"1"']          # string literals for int cols
_STRING_EDGE_CODES = ['""', '"0"', '"-0"', '"a"', '"z"', '"null"', '"NULL"', '" "']
_DATE_EDGE_CODES   = ['1970-01-01', '2038-01-19', '2000-01-01', '9999-12-31', '0001-01-01']


class _RawLiteralExpr(Expr):
    """Wraps a pre-formed Python literal string so it acts like any other Expr."""
    def __init__(self, code: str, shape):
        self._code = code
        self.shape = shape

    def decide_parameters(self, **kwargs) -> '_RawLiteralExpr':
        return self

    def emit_code(self, **kwargs) -> str:
        return self._code

    def emit_code_flink(self, **kwargs) -> str:
        return self._code


class _DateEdgeLiteralExpr(Expr):
    """Date edge literal: emits a string for Spark, a proper DATE for Flink."""
    def __init__(self, date_str: str):
        from generator.shape import DateColumn
        self._date_str = date_str  # e.g. '2038-01-19'
        self.shape = DateColumn(name=None)

    def decide_parameters(self, **kwargs) -> '_DateEdgeLiteralExpr':
        return self

    def emit_code(self, **kwargs) -> str:
        return f'"{self._date_str}"'  # Spark coerces string → date

    def emit_code_flink(self, **kwargs) -> str:
        return f'T.lit(datetime.date.fromisoformat("{self._date_str}"))'


def _edge_bound(col_type: str) -> Expr:
    """Return a special/edge literal Expr for the given column type."""
    if col_type == 'int':
        from generator.shape import IntColumn, StringColumn
        # 10% chance of a cross-type string literal
        if sample_biased_bool(0.10):
            return _RawLiteralExpr(sample_from(_INT_CROSS_CODES), StringColumn(name=None))
        return _RawLiteralExpr(sample_from(_INT_EDGE_CODES), IntColumn(name=None))
    elif col_type == 'string':
        from generator.shape import StringColumn
        return _RawLiteralExpr(sample_from(_STRING_EDGE_CODES), StringColumn(name=None))
    elif col_type == 'date':
        return _DateEdgeLiteralExpr(sample_from(_DATE_EDGE_CODES))
    else:
        raise GenerationError(f"BetweenExpr: unsupported type '{col_type}'")


def _make_bound(col_type: str, ctx: GenContext, from_tables: List[str],
                rem_depth: int, **kwargs) -> Expr:
    """Return an Expr to use as a between-bound.

    60 % → ExprFactory (may produce ColumnRef, IntLiteral, string func, …)
    40 % → edge/special literal (with possible cross-type variant)
    """
    if sample_biased_bool(0.60) and rem_depth > 0:
        try:
            factory = ctx.expr_factory_cls(required_types=[col_type])
            return factory.get_expr(ctx=ctx, from_tables=from_tables,
                                    rem_depth=rem_depth, **kwargs)
        except GenerationError:
            pass   # fall through to edge literal
    return _edge_bound(col_type)


# ── BetweenExpr ────────────────────────────────────────────────────────────────

_SUPPORTED_TYPES = ['int', 'string', 'date']


class BetweenExpr(BoolExpr):
    """col.between(lo, hi)  →  bool

    The column is chosen first; lo and hi are sampled independently using
    ExprFactory or edge literals (see module docstring).
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          rem_depth: int = 3, **kwargs) -> 'BetweenExpr':
        from generator.expr.columnref import ColumnRef
        from generator.shape import BoolColumn

        col_ref = ColumnRef()
        col_ref.decide_parameters(ctx=ctx, from_tables=from_tables,
                                  required_types=_SUPPORTED_TYPES)

        col_type = col_ref.shape.type   # 'int' | 'string' | 'date'

        # rem_depth - 1 to avoid infinite recursion if factory picks BetweenExpr
        bound_depth = max(0, rem_depth - 1)
        self.col_ref = col_ref
        self.lo_expr = _make_bound(col_type, ctx, from_tables, bound_depth, **kwargs)
        self.hi_expr = _make_bound(col_type, ctx, from_tables, bound_depth, **kwargs)
        self.shape   = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        c  = self.col_ref.emit_code(**kwargs)
        lo = self.lo_expr.emit_code(**kwargs)
        hi = self.hi_expr.emit_code(**kwargs)
        return f"{c}.between({lo}, {hi})"

    def emit_code_flink(self, **kwargs) -> str:
        c  = self.col_ref.emit_code_flink(**kwargs)
        lo = self.lo_expr.emit_code_flink(**kwargs)
        hi = self.hi_expr.emit_code_flink(**kwargs)
        return f"({c}).between({lo}, {hi})"
