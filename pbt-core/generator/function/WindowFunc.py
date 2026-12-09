"""Window functions for use in WindowOp.

These are partition-level aggregation window functions (no orderBy) to ensure
deterministic results. Each class selects a column and emits a PySpark window
function expression.
"""

from dataclasses import replace
from generator.program.GenContext import GenContext
from generator.expr.columnref import ColumnRef
from generator.shape import IntColumn, DoubleColumn
from generator.util import sample_from
from error.Error import GenerationError


class WindowFunc:
    """Base class for window functions used in WindowOp."""

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowFunc':
        raise NotImplementedError

    def emit_code(self) -> str:
        raise NotImplementedError

    @property
    def output_column(self):
        raise NotImplementedError


class WindowSumWF(WindowFunc):
    """F.sum(col) over partition — returns int for int input, double for float/double."""

    _INPUT_TYPES = ['int', 'float', 'double']

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowSumWF':
        cols = ctx.get_all_referencable_columns([father_df], required_types=self._INPUT_TYPES)
        if not cols:
            raise GenerationError(f"No numeric columns in {father_df} for WindowSumWF")
        self._col = sample_from(cols)
        if self._col.type == 'int':
            self._output_column = IntColumn(name=None, nullable=True)
        else:
            self._output_column = DoubleColumn(name=None, nullable=True)
        return self

    def emit_code(self) -> str:
        return f"F.sum(F.col('{self._col.name}'))"

    @property
    def output_column(self):
        return self._output_column


class WindowAvgWF(WindowFunc):
    """F.avg(col) over partition — always returns DoubleColumn."""

    _INPUT_TYPES = ['int', 'float', 'double']

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowAvgWF':
        cols = ctx.get_all_referencable_columns([father_df], required_types=self._INPUT_TYPES)
        if not cols:
            raise GenerationError(f"No numeric columns in {father_df} for WindowAvgWF")
        self._col = sample_from(cols)
        self._output_column = DoubleColumn(name=None, nullable=True)
        return self

    def emit_code(self) -> str:
        return f"F.avg(F.col('{self._col.name}'))"

    @property
    def output_column(self):
        return self._output_column


class WindowCountWF(WindowFunc):
    """F.count(col) over partition — counts non-null values, returns IntColumn."""

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowCountWF':
        cols = ctx.get_all_referencable_columns([father_df])
        # Filter to columns with names (needed for F.col reference)
        cols = [c for c in cols if c.name is not None]
        if not cols:
            raise GenerationError(f"No referencable columns in {father_df} for WindowCountWF")
        self._col = sample_from(cols)
        self._output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self) -> str:
        return f"F.count(F.col('{self._col.name}'))"

    @property
    def output_column(self):
        return self._output_column


class WindowMinWF(WindowFunc):
    """F.min(col) over partition — returns same type as input column."""

    _INPUT_TYPES = ['int', 'string', 'date', 'timestamp', 'float', 'double']

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowMinWF':
        cols = ctx.get_all_referencable_columns([father_df], required_types=self._INPUT_TYPES)
        if not cols:
            raise GenerationError(f"No suitable columns in {father_df} for WindowMinWF")
        self._col = sample_from(cols)
        self._output_column = replace(self._col, name=None, qualifier=None)
        return self

    def emit_code(self) -> str:
        return f"F.min(F.col('{self._col.name}'))"

    @property
    def output_column(self):
        return self._output_column


class WindowMaxWF(WindowFunc):
    """F.max(col) over partition — returns same type as input column."""

    _INPUT_TYPES = ['int', 'string', 'date', 'timestamp', 'float', 'double']

    def decide_parameters(self, ctx: GenContext, father_df: str, **kwargs) -> 'WindowMaxWF':
        cols = ctx.get_all_referencable_columns([father_df], required_types=self._INPUT_TYPES)
        if not cols:
            raise GenerationError(f"No suitable columns in {father_df} for WindowMaxWF")
        self._col = sample_from(cols)
        self._output_column = replace(self._col, name=None, qualifier=None)
        return self

    def emit_code(self) -> str:
        return f"F.max(F.col('{self._col.name}'))"

    @property
    def output_column(self):
        return self._output_column


# Weighted list for WindowOp to sample from
WINDOW_FUNC_CHOICES = [
    (WindowSumWF,   1.0),
    (WindowAvgWF,   1.0),
    (WindowCountWF, 0.8),
    (WindowMinWF,   0.6),
    (WindowMaxWF,   0.6),
]
