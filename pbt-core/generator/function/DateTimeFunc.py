"""
Datetime column expressions.

In PySpark there are two temporal types:
  - DateType      (date only, no time component)
  - TimestampType (date + time, microsecond precision)

Functions that accept both date and timestamp:
  YearFunc, MonthFunc, DayOfMonthFunc, WeekOfYearFunc, DateFormatFunc

Functions that accept only timestamp:
  HourFunc, MinuteFunc, SecondFunc

Functions that produce date from date:
  DateAddFunc, DateSubFunc

Functions that produce int from two dates:
  DateDiffFunc

Version notes:
  DayOfWeekFunc, DayOfYearFunc: require Spark 2.3+
  All others: available since Spark 1.5+
"""
from __future__ import annotations
from typing import List
from generator.program.GenContext import GenContext
from generator.expr.expr import Expr
from generator.util import sample_from, sample_int


# ── helpers ─────────────────────────────────────────────────────────────────────

def _pick_col(ctx, from_tables, required_types):
    """Return a referencable column of the given types, or raise GenerationError."""
    from generator.expr.columnref import ColumnRef
    ref = ColumnRef()
    return ref.decide_parameters(ctx=ctx, from_tables=from_tables, required_types=required_types)


# ── date or timestamp → int ──────────────────────────────────────────────────────

class _DateOrTsToIntFunc(Expr):
    """Base: F.<func>(date_or_ts) → int, works for both date and timestamp."""
    _SPARK_FN: str = None

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> '_DateOrTsToIntFunc':
        from generator.shape import IntColumn
        self.col = _pick_col(ctx, from_tables, required_types=['date', 'timestamp'])
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.{self._SPARK_FN}({self.col.emit_code(**kwargs)})"


class YearFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "year"

class MonthFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "month"

class DayOfMonthFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "dayofmonth"

class WeekOfYearFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "weekofyear"

class DayOfWeekFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "dayofweek"

    @property
    def version(self) -> str:
        return "2.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DayOfWeekFunc':
        from error.Error import UnsupportedVersionError
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(f"dayofweek requires Spark 2.3+, got {ctx.pyspark_version}")
        return super().decide_parameters(ctx, from_tables, **kwargs)

class DayOfYearFunc(_DateOrTsToIntFunc):
    _SPARK_FN = "dayofyear"

    @property
    def version(self) -> str:
        return "2.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DayOfYearFunc':
        from error.Error import UnsupportedVersionError
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(f"dayofyear requires Spark 2.3+, got {ctx.pyspark_version}")
        return super().decide_parameters(ctx, from_tables, **kwargs)


# ── timestamp → int ──────────────────────────────────────────────────────────────

class _TsToIntFunc(Expr):
    """Base: F.<func>(timestamp) → int, timestamp only."""
    _SPARK_FN: str = None

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> '_TsToIntFunc':
        from generator.shape import IntColumn
        self.col = _pick_col(ctx, from_tables, required_types=['timestamp'])
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.{self._SPARK_FN}({self.col.emit_code(**kwargs)})"


class HourFunc(_TsToIntFunc):
    _SPARK_FN = "hour"

class MinuteFunc(_TsToIntFunc):
    _SPARK_FN = "minute"

class SecondFunc(_TsToIntFunc):
    _SPARK_FN = "second"


# ── date + int → date ────────────────────────────────────────────────────────────

_DATE_OFFSET_RANGE = (-365, 365)

class DateAddFunc(Expr):
    """F.date_add(date_col, N) → date."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DateAddFunc':
        from generator.shape import DateColumn
        self.col = _pick_col(ctx, from_tables, required_types=['date'])
        self.days = sample_int(*_DATE_OFFSET_RANGE)
        self.shape = DateColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.date_add({self.col.emit_code(**kwargs)}, {self.days})"


class DateSubFunc(Expr):
    """F.date_sub(date_col, N) → date."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DateSubFunc':
        from generator.shape import DateColumn
        self.col = _pick_col(ctx, from_tables, required_types=['date'])
        self.days = sample_int(0, 365)
        self.shape = DateColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.date_sub({self.col.emit_code(**kwargs)}, {self.days})"


# ── two dates → int ───────────────────────────────────────────────────────────────

class DateDiffFunc(Expr):
    """F.datediff(end_date, start_date) → int (number of days)."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DateDiffFunc':
        from generator.shape import IntColumn
        self.end_col = _pick_col(ctx, from_tables, required_types=['date'])
        self.start_col = _pick_col(ctx, from_tables, required_types=['date'])
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        end = self.end_col.emit_code(**kwargs)
        start = self.start_col.emit_code(**kwargs)
        return f"F.datediff({end}, {start})"


# ── date or timestamp → string ─────────────────────────────────────────────────

_DATE_FORMATS = [
    "yyyy-MM-dd",
    "MM/dd/yyyy",
    "yyyyMMdd",
    "yyyy-MM-dd HH:mm:ss",
    "dd-MMM-yyyy",
    "F",
]

class DateFormatFunc(Expr):
    """F.date_format(date_or_ts, fmt) → string."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'DateFormatFunc':
        from generator.shape import StringColumn
        self.col = _pick_col(ctx, from_tables, required_types=['date', 'timestamp'])
        self.fmt = sample_from(_DATE_FORMATS)
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.date_format({self.col.emit_code(**kwargs)}, '{self.fmt}')"


# ── date + months → date ─────────────────────────────────────────────────────────

class AddMonthsFunc(Expr):
    """F.add_months(date_col, N) → date. Spark 1.5+."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'AddMonthsFunc':
        from generator.shape import DateColumn
        self.col = _pick_col(ctx, from_tables, required_types=['date'])
        self.months = sample_int(1, 12)
        self.shape = DateColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.add_months({self.col.emit_code(**kwargs)}, {self.months})"


# ── timestamp + timezone → timestamp ─────────────────────────────────────────────

_TIMEZONES = [
    'UTC', 'America/New_York', 'Asia/Tokyo', 'Europe/Paris',
    # TODO: add 'INVALID_TZ' later to trigger crash-vs-result drift
]

class FromUtcTimestampFunc(Expr):
    """F.from_utc_timestamp(ts_col, tz) → timestamp. Spark 1.5+."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'FromUtcTimestampFunc':
        from generator.shape import TimestampColumn
        self.col = _pick_col(ctx, from_tables, required_types=['timestamp'])
        self.tz = sample_from(_TIMEZONES)
        self.shape = TimestampColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.from_utc_timestamp({self.col.emit_code(**kwargs)}, '{self.tz}')"
