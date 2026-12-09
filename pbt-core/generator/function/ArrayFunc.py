"""
PySpark Array Functions.

Covers: array_contains, array_distinct, array_except, array_filter (SQL),
        array_insert, array_intersect, array_join, array_max, array_min,
        array_remove, array_repeat, array_union, arrays_overlap.

All functions operate on ArrayColumn inputs.  Two-array functions require
both arrays to share the same element type (picked from existing array cols).

Version notes:
    array_insert  — 3.4+
    array_filter  — 2.4+ (SQL form, not HOF lambda form)
    others        — 2.4+
"""

from typing import List
from dataclasses import replace

from generator.function.function import Function
from generator.program.GenContext import GenContext
from generator.expr.columnref import ColumnRef
from generator.shape import (
    ArrayColumn, BoolColumn, IntColumn, StringColumn, Column,
)
from generator.util import sample_from, sample_int, sample_bool
from error.Error import GenerationError, UnsupportedVersionError


# ── helpers ──────────────────────────────────────────────────────────────────

def _array_cols(ctx: GenContext, from_tables: List[str]) -> List[ArrayColumn]:
    """All referencable ArrayColumns that have a known element_type."""
    cols = ctx.get_all_referencable_columns(from_tables, required_types=['array'])
    return [c for c in cols
            if isinstance(c, ArrayColumn) and c.element_type is not None and c.name is not None]


def _pair_array_cols(ctx: GenContext, from_tables: List[str]):
    """Pick two array columns that share the same element type signature.

    Returns (col_a, col_b) or raises GenerationError.
    """
    arr_cols = _array_cols(ctx, from_tables)
    if len(arr_cols) < 1:
        raise GenerationError("No array columns available")

    # Group by element type signature
    by_type: dict = {}
    for c in arr_cols:
        sig = c.element_type.type_signature
        by_type.setdefault(sig, []).append(c)

    # Find a type that has >= 2 distinct columns (by name) or allow same col twice
    candidates = [cols for cols in by_type.values() if len(cols) >= 1]
    if not candidates:
        raise GenerationError("No matching array column pairs")

    group = sample_from(candidates)
    col_a = sample_from(group)
    # Prefer a different column, fall back to same if only one exists
    others = [c for c in group if c.name != col_a.name]
    col_b = sample_from(others) if others else col_a
    return col_a, col_b


def _elem_literal(elem_col: Column) -> str:
    """Produce a F.lit(...) literal compatible with elem_col's type."""
    t = elem_col.type
    if t == 'int':
        return f"F.lit({sample_int(-5, 5)})"
    elif t in ('float', 'double'):
        return f"F.lit({round(sample_int(-5, 5) * 0.5, 1)})"
    elif t == 'string':
        return "F.lit('a')"
    elif t == 'bool':
        v = 'True' if sample_bool() else 'False'
        return f"F.lit({v})"
    else:
        return "F.lit(None)"


def _elem_raw_literal(elem_col: Column) -> str:
    """Produce a raw Python literal (no F.lit) compatible with elem_col's type.

    Used for array_contains where PySpark 2.4 does not accept a Column as the
    second argument — only plain Python values are supported there.
    """
    t = elem_col.type
    if t == 'int':
        return str(sample_int(-5, 5))
    elif t in ('float', 'double'):
        return str(round(sample_int(-5, 5) * 0.5, 1))
    elif t == 'string':
        return "'a'"
    elif t == 'bool':
        return 'True' if sample_bool() else 'False'
    else:
        return 'None'


# ── single-array → bool ───────────────────────────────────────────────────────

class ArrayContainsFunc(Function):
    """array_contains(array_col, value) → bool.  v1.5

    Returns true if the array contains the literal value.
    The literal is sampled to match the element type.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayContainsFunc':
        arr_cols = _array_cols(ctx, from_tables)
        if not arr_cols:
            raise GenerationError("No array columns for ArrayContainsFunc")
        self._arr = sample_from(arr_cols)
        self._val = _elem_raw_literal(self._arr.element_type)
        self.output_column = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_contains(F.col('{self._arr.name}'), {self._val})"


class ArraysOverlapFunc(Function):
    """arrays_overlap(arr1, arr2) → bool.  v2.4

    Returns true if arr1 and arr2 share at least one element.
    Both arrays must have the same element type.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArraysOverlapFunc':
        self._a, self._b = _pair_array_cols(ctx, from_tables)
        self.output_column = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.arrays_overlap(F.col('{self._a.name}'), F.col('{self._b.name}'))"


# ── single-array → scalar ─────────────────────────────────────────────────────

_ORDERABLE_TYPES = {'int', 'float', 'double', 'string', 'date', 'timestamp'}


_ORDERABLE_TYPES = {'int', 'float', 'double', 'string', 'date', 'timestamp'}


class ArrayMaxFunc(Function):
    """array_max(array_col) → element_type.  v2.4

    Returns the max element (null if array is null or empty).
    Accepts optional required_element_types kwarg (list of type strings) to
    constrain which array columns are eligible — set by the factory so that
    the output type matches the caller's required_type.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          required_element_types: List[str] = None, **kwargs) -> 'ArrayMaxFunc':
        allowed = set(required_element_types) & _ORDERABLE_TYPES if required_element_types else _ORDERABLE_TYPES
        arr_cols = [c for c in _array_cols(ctx, from_tables)
                    if c.element_type.type in allowed]
        if not arr_cols:
            raise GenerationError(f"No array columns with element type {allowed} for ArrayMaxFunc")
        self._arr = sample_from(arr_cols)
        self.output_column = replace(self._arr.element_type, name=None, qualifier=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_max(F.col('{self._arr.name}'))"


class ArrayMinFunc(Function):
    """array_min(array_col) → element_type.  v2.4

    Accepts optional required_element_types kwarg to constrain element type.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          required_element_types: List[str] = None, **kwargs) -> 'ArrayMinFunc':
        allowed = set(required_element_types) & _ORDERABLE_TYPES if required_element_types else _ORDERABLE_TYPES
        arr_cols = [c for c in _array_cols(ctx, from_tables)
                    if c.element_type.type in allowed]
        if not arr_cols:
            raise GenerationError(f"No array columns with element type {allowed} for ArrayMinFunc")
        self._arr = sample_from(arr_cols)
        self.output_column = replace(self._arr.element_type, name=None, qualifier=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_min(F.col('{self._arr.name}'))"


class ArrayJoinFunc(Function):
    """array_join(array_col, delimiter[, null_replacement]) → string.  v2.4

    Concatenates elements of an array<string> into a single string.
    Only applicable to string arrays.
    """

    _DELIMS = [',', '-', ' ', '|', '/']

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayJoinFunc':
        arr_cols = [c for c in _array_cols(ctx, from_tables)
                    if c.element_type.type == 'string']
        if not arr_cols:
            raise GenerationError("No array<string> columns for ArrayJoinFunc")
        self._arr = sample_from(arr_cols)
        self._delim = sample_from(self._DELIMS)
        self._null_rep = sample_from(['', 'null', 'N/A']) if sample_bool() else None
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        if self._null_rep is not None:
            return f"F.array_join(F.col('{self._arr.name}'), '{self._delim}', '{self._null_rep}')"
        return f"F.array_join(F.col('{self._arr.name}'), '{self._delim}')"


# ── single-array → array (same element type) ──────────────────────────────────

class ArrayDistinctFunc(Function):
    """array_distinct(array_col) → array (deduplicated).  v2.4"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayDistinctFunc':
        arr_cols = _array_cols(ctx, from_tables)
        if not arr_cols:
            raise GenerationError("No array columns for ArrayDistinctFunc")
        self._arr = sample_from(arr_cols)
        self.output_column = ArrayColumn(
            element_type=replace(self._arr.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_distinct(F.col('{self._arr.name}'))"


class ArrayRemoveFunc(Function):
    """array_remove(array_col, element) → array (element removed).  v2.4"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayRemoveFunc':
        arr_cols = _array_cols(ctx, from_tables)
        if not arr_cols:
            raise GenerationError("No array columns for ArrayRemoveFunc")
        self._arr = sample_from(arr_cols)
        self._val = _elem_literal(self._arr.element_type)
        self.output_column = ArrayColumn(
            element_type=replace(self._arr.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_remove(F.col('{self._arr.name}'), {self._val})"


class ArrayRepeatFunc(Function):
    """array_repeat(element_col_or_lit, count) → array.  v2.4

    Uses a ColumnRef as the element (repeated count times).
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayRepeatFunc':
        self._elem = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables)
        self._count = sample_int(0, 4)
        self.output_column = ArrayColumn(
            element_type=replace(self._elem.shape, name=None, qualifier=None, nullable=True),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_repeat({self._elem.emit_code()}, {self._count})"


class ArrayInsertFunc(Function):
    """array_insert(array_col, pos, value) → array.  v3.4

    pos is 1-indexed; negative pos inserts from the end.
    """

    @property
    def version(self) -> str:
        return "3.4"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayInsertFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        arr_cols = _array_cols(ctx, from_tables)
        if not arr_cols:
            raise GenerationError("No array columns for ArrayInsertFunc")
        self._arr = sample_from(arr_cols)
        self._pos = sample_from([-2, -1, 1, 2, 3])
        self._val = _elem_literal(self._arr.element_type)
        self.output_column = ArrayColumn(
            element_type=replace(self._arr.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_insert(F.col('{self._arr.name}'), {self._pos}, {self._val})"


# ── two-array → array (same element type) ─────────────────────────────────────

class ArrayExceptFunc(Function):
    """array_except(arr1, arr2) → array (elements in arr1 not in arr2).  v2.4

    Both arrays must have the same element type.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayExceptFunc':
        self._a, self._b = _pair_array_cols(ctx, from_tables)
        self.output_column = ArrayColumn(
            element_type=replace(self._a.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_except(F.col('{self._a.name}'), F.col('{self._b.name}'))"


class ArrayIntersectFunc(Function):
    """array_intersect(arr1, arr2) → array (common elements).  v2.4"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayIntersectFunc':
        self._a, self._b = _pair_array_cols(ctx, from_tables)
        self.output_column = ArrayColumn(
            element_type=replace(self._a.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_intersect(F.col('{self._a.name}'), F.col('{self._b.name}'))"


class ArrayUnionFunc(Function):
    """array_union(arr1, arr2) → array (distinct elements from both).  v2.4"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ArrayUnionFunc':
        self._a, self._b = _pair_array_cols(ctx, from_tables)
        self.output_column = ArrayColumn(
            element_type=replace(self._a.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.array_union(F.col('{self._a.name}'), F.col('{self._b.name}'))"


# HOF-style (SQL built-in form, not lambda): array_filter
# Note: F.filter(..., lambda) is HOFFunc.FilterArrayFunc. This is the
# column-expression form introduced in Spark 3.1 via SQL built-ins.
# We expose it here as a simple single-array → array op using the HOF form
# (same underlying Catalyst node: ArrayFilter).  To avoid confusion, we alias
# through HOFFunc so no duplicate Catalyst node is produced.
# → FilterArrayFunc is already registered in factory.py; skip here.
