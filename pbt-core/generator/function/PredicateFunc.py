from generator.expr.columnref import ColumnRef
from generator.function.function import Function
from generator.program.GenContext import GenContext
from generator.util import sample_from, sample_int, sample_float, sample_string, sample_bool
from error.Error import GenerationError, UnsupportedVersionError
from typing import List, Optional, TYPE_CHECKING


if TYPE_CHECKING:
    from generator.shape import Column

class PredicateFunc(Function):
    """Base class for boolean predicate functions that apply to columns."""

    def __init__(self):
        self.col = None
        self.shape: Optional['Column'] = None  # Output column shape, set by decide_parameters

    def emit_code(self, **kwargs) -> str:
        raise NotImplementedError("Subclasses must implement this method")


class IsNaNFunc(PredicateFunc):
    """Check if numeric value is NaN."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], base_types: List[str] = None, **kwargs) -> 'IsNaNFunc':
        # IsNaN only works on numeric types
        if base_types is None:
            base_types = ['int', 'float', 'double']
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=base_types, **kwargs)

        # Set shape to BoolColumn (isnan returns bool)
        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)

        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"F.isnan({col_code})"

    def emit_code_flink(self, **kwargs) -> str:
        raise NotImplementedError("IsNaNFunc: Flink has no NaN semantics (NaN becomes NULL)")


class IsNullFunc(PredicateFunc):
    """Check if value is null."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], base_types: List[str] = None, **kwargs) -> 'IsNullFunc':
        # IsNull works on any type
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=base_types, **kwargs)

        # Set shape to BoolColumn (isnull returns bool)
        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)

        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"F.isnull({col_code})"

    def emit_code_flink(self, **kwargs) -> str:
        col_code = self.col.emit_code_flink(**kwargs)
        return f"({col_code}).is_null"


class IsNotNullFunc(PredicateFunc):
    """Check if value is not null."""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], base_types: List[str] = None, **kwargs) -> 'IsNotNullFunc':
        # IsNotNull works on any type
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=base_types, **kwargs)

        # Set shape to BoolColumn (isnotnull returns bool)
        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)

        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"{col_code}.isNotNull()"

    def emit_code_flink(self, **kwargs) -> str:
        col_code = self.col.emit_code_flink(**kwargs)
        return f"({col_code}).is_not_null"


class IsInExpr(PredicateFunc):
    """col.isin([v1, v2, ...]) — true if the column value is in the list."""

    def _sample_values(self, col_type: str) -> List[str]:
        n = sample_int(2, 4)
        if col_type == 'int':
            values = [str(sample_int(-10, 10)) for _ in range(n)]
        elif col_type in ('float', 'double'):
            values = [str(round(sample_float(-10.0, 10.0), 3)) for _ in range(n)]
            if sample_bool():
                values.append('float("nan")')
        elif col_type == 'string':
            values = [f"'{sample_string(1, 3)}'" for _ in range(n)]
        elif col_type == 'bool':
            values = ['True', 'False']
        else:
            raise GenerationError(f"IsInExpr: unsupported column type '{col_type}'")
        if sample_bool():
            values.append('None')
        return values

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], base_types: List[str] = None, **kwargs) -> 'IsInExpr':
        if base_types is None:
            base_types = ['int', 'float', 'double', 'string', 'bool']
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=base_types, **kwargs)
        self.values = self._sample_values(self.col.shape.type)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"{col_code}.isin([{', '.join(self.values)}])"

    def emit_code_flink(self, **kwargs) -> str:
        col_code = self.col.emit_code_flink(**kwargs)
        # Flink's in_() cannot handle NaN (BigDecimal conversion fails)
        flink_values = [v for v in self.values if v != 'float("nan")']
        if not flink_values:
            flink_values = ['None']
        return f"({col_code}).in_({', '.join(flink_values)})"


class NotIsInExpr(IsInExpr):
    """~col.isin([v1, v2, ...])"""

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"~{col_code}.isin([{', '.join(self.values)}])"

    def emit_code_flink(self, **kwargs) -> str:
        col_code = self.col.emit_code_flink(**kwargs)
        flink_values = [v for v in self.values if v != 'float("nan")']
        if not flink_values:
            flink_values = ['None']
        return f"~({col_code}).in_({', '.join(flink_values)})"


class LikeExpr(PredicateFunc):
    """col.like(pattern) — SQL LIKE match on a string column."""

    def _sample_pattern(self) -> str:
        chars = sample_string(1, 2)
        mode = sample_int(0, 2)
        if mode == 0:
            return f"{chars}%"
        elif mode == 1:
            return f"%{chars}"
        else:
            return f"%{chars}%"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LikeExpr':
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=['string'], **kwargs)
        self.pattern = self._sample_pattern()

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"{col_code}.like('{self.pattern}')"

    def emit_code_flink(self, **kwargs) -> str:
        col_code = self.col.emit_code_flink(**kwargs)
        return f"({col_code}).like('{self.pattern}')"


class RLikeExpr(PredicateFunc):
    """col.rlike(pattern) — regex match on a string column."""

    _PATTERNS = [
        "^[a-z]+$",
        "^[A-Z]",
        "[0-9]+",
        "^.{2,4}$",
        "[aeiou]",
    ]

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RLikeExpr':
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=['string'], **kwargs)
        self.pattern = sample_from(self._PATTERNS)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"{col_code}.rlike('{self.pattern}')"


class RegexpLikeExpr(PredicateFunc):
    """F.regexp_like(col, pattern) — function-form regex match on a string column (Spark 3.5+)."""

    @property
    def version(self) -> str: return "3.5"

    _PATTERNS = [
        "^[a-z]+$",
        "^[A-Z]",
        "[0-9]+",
        "^.{2,4}$",
        "[aeiou]",
    ]

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RegexpLikeExpr':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx, from_tables=from_tables, required_types=['string'], **kwargs)
        self.pattern = sample_from(self._PATTERNS)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        col_code = self.col.emit_code(**kwargs)
        return f"F.regexp_like({col_code}, F.lit('{self.pattern}'))"


# ── CaseWhen ──────────────────────────────────────────────────────────────────

class CaseWhenFunc(Function):
    """F.when(cond, val).otherwise(default) → column of value type.  v1.4

    Generates a single WHEN branch + OTHERWISE.  Output type is constrained
    by required_value_types so the factory can produce a specific output type.
    """

    @property
    def version(self) -> str:
        return "1.4"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          required_value_types: List[str] = None, **kwargs) -> 'CaseWhenFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        from generator.shape import BoolColumn

        # Condition: any bool column
        bool_cols = ctx.get_all_referencable_columns(from_tables, required_types=['bool'])
        if not bool_cols:
            raise GenerationError("No bool columns for CaseWhenFunc condition")
        self._cond = sample_from(bool_cols)

        # Value columns: constrained to required_value_types if specified
        vtypes = required_value_types or ['int', 'float', 'double', 'string', 'bool']
        val_cols = ctx.get_all_referencable_columns(from_tables, required_types=vtypes)
        if not val_cols:
            raise GenerationError(f"No columns of types {vtypes} for CaseWhenFunc value")

        self._then = sample_from(val_cols)
        # otherwise picks another column of the same type for consistency
        same_type_cols = [c for c in val_cols if c.type == self._then.type]
        self._else = sample_from(same_type_cols) if same_type_cols else self._then

        from dataclasses import replace
        self.output_column = replace(self._then, name=None, qualifier=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        cond = f"F.col('{self._cond.name}')"
        then = f"F.col('{self._then.name}')"
        els  = f"F.col('{self._else.name}')"
        return f"F.when({cond}, {then}).otherwise({els})"


# ── EqualNullSafe ─────────────────────────────────────────────────────────────

class EqualNullSafeFunc(Function):
    """col1.eqNullSafe(col2) → bool.  v3.0+

    Like == but treats null == null as True (three-valued logic → two-valued).
    Both columns must share the same type so the comparison is meaningful.
    """

    @property
    def version(self) -> str: return "3.0"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'EqualNullSafeFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        from generator.shape import BoolColumn

        # Pick any column, then find another of the same type
        all_cols = ctx.get_all_referencable_columns(from_tables)
        if not all_cols:
            raise GenerationError("No columns for EqualNullSafeFunc")

        col_a = sample_from(all_cols)
        # Use type_signature (not just type) so struct/array columns must match exactly
        same_type = [c for c in all_cols if c.type_signature == col_a.type_signature]
        col_b = sample_from(same_type)  # may be the same column — still valid

        self._a = col_a
        self._b = col_b
        self.output_column = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.col('{self._a.name}').eqNullSafe(F.col('{self._b.name}'))"
