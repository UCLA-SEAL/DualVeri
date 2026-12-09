"""
PairedExpr — expressions that have a Python-UDF form and an equivalent
native PySpark form (P2: UDF Counterpart Equivalence Rewrite).

Design principle:
    For any value v where BOTH forms are well-defined (non-null, non-NaN),
    emit_python_udf() and emit_pyspark_expr() must produce the same result.
    Divergence on edge cases (NaN, null) is what we are testing for.

Usage pattern in UDFRewriteProgram:
    expr.emit_python_udf()   -> UDF-based column expression string
    expr.emit_pyspark_expr() -> native PySpark expression string

Adding a new PairedExpr:
    Subclass PairedExpr, set is_bool if it returns bool, implement
    emit_python_udf / emit_pyspark_expr, then add to PRED_REGISTRY:
        PRED_REGISTRY["MyExpr"] = MyExprClass
    Or pass directly: UDFRewriteProgram().get_test(expr_class=MyExprClass)
"""

from generator.expr.expr import Expr
from generator.expr.columnref import ColumnRef
from generator.program.GenContext import GenContext
from generator.util import sample_from, sample_int, sample_float, sample_string
from error.Error import GenerationError
from typing import List, Optional, TYPE_CHECKING

if TYPE_CHECKING:
    from generator.shape import Column


# ── Base ──────────────────────────────────────────────────────────────────────

class PairedExpr(Expr):
    """
    Base class for a UDF ↔ native PySpark expression pair (P2).

    SLOTS (class-level):
        min_version : str    Minimum PySpark version required (default "2.0")
        is_bool     : bool   True if the expression returns a boolean column;
                             bool exprs may be used in filter() or withColumn(),
                             non-bool exprs are withColumn()-only.

    METHODS TO IMPLEMENT:
        emit_python_udf(**kwargs)   -> str   UDF-based column expression string
        emit_pyspark_expr(**kwargs) -> str   Native PySpark expression string

    OPTIONAL OVERRIDE:
        decide_parameters(ctx, from_tables, **kwargs) -> PairedExpr
            Sample random column refs and constants; must return self.
    """

    # SLOT 1
    min_version: str = "2.0"
    # SLOT 2
    is_bool: bool = False   # override to True in boolean-predicate subclasses

    def emit_python_udf(self, **kwargs) -> str:
        raise NotImplementedError

    def emit_pyspark_expr(self, **kwargs) -> str:
        raise NotImplementedError

    def emit_code(self, is_python_udf: bool = False, **kwargs) -> str:
        if is_python_udf:
            return self.emit_python_udf(**kwargs)
        return self.emit_pyspark_expr(**kwargs)


# ── Boolean predicates (can be used in filter OR withColumn) ──────────────────

class NumericGreaterThanPE(PairedExpr):
    """col > threshold  (null-safe)

    Python UDF:   x is not None and x > threshold
    PySpark:      col.isNotNull() & ~isnan(col) & (col > threshold)   [float/double]
                  col.isNotNull() & (col > threshold)                 [int]
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['int', 'float', 'double']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        if self.col_type in ('float', 'double'):
            self.threshold = round(sample_float(-5.0, 5.0), 2)
        else:
            self.threshold = sample_int(-5, 5)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        if self.col_type in ('float', 'double'):
            return f"({c}.isNotNull() & ~F.isnan({c}) & ({c} > {self.threshold}))"
        return f"({c}.isNotNull() & ({c} > {self.threshold}))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x is not None and x > {self.threshold}, "
            f"BooleanType())({c})"
        )


class BetweenPE(PairedExpr):
    """low <= col <= high  (null propagates; NaN → False on both sides)

    Python UDF:  (x >= low and x <= high) if x is not None else None
    PySpark:     col.between(low, high)
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['int', 'float', 'double']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        if self.col_type in ('float', 'double'):
            self.low  = round(sample_float(-5.0, 3.0), 2)
            self.high = round(sample_float(self.low, 5.0), 2)
        else:
            self.low  = sample_int(-5, 3)
            self.high = sample_int(self.low, 5)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"{c}.between({self.low}, {self.high})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: (x >= {self.low} and x <= {self.high}) "
            f"if x is not None else None, BooleanType())({c})"
        )


class StartsWithPE(PairedExpr):
    """col.startswith(prefix)  (null-safe: null → False)

    Python UDF:  x is not None and x.startswith(prefix)
    PySpark:     col.isNotNull() & col.startswith(prefix)
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        self.prefix = sample_string(1, 2)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"({c}.isNotNull() & {c}.startswith('{self.prefix}'))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x is not None and x.startswith('{self.prefix}'), "
            f"BooleanType())({c})"
        )


class ContainsPE(PairedExpr):
    """pattern in col  (null-safe: null → False)

    Python UDF:  x is not None and pattern in x
    PySpark:     col.isNotNull() & col.contains(pattern)
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        self.pattern = sample_string(1, 2)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"({c}.isNotNull() & {c}.contains('{self.pattern}'))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x is not None and '{self.pattern}' in x, "
            f"BooleanType())({c})"
        )


class MembershipPE(PairedExpr):
    """col.isin(members)  (null-safe: null → False)

    Python UDF:  x in [v1, v2, ...]
    PySpark:     F.when(col.isNull(), F.lit(False)).otherwise(col.isin(...))
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['int', 'string']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        n = sample_int(2, 4)
        if self.col_type == 'int':
            self.members = [sample_int(-5, 5) for _ in range(n)]
        else:
            self.members = [sample_string(1, 2) for _ in range(n)]

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        if self.col_type == 'int':
            vals = ', '.join(str(v) for v in self.members)
        else:
            vals = ', '.join(f"'{v}'" for v in self.members)
        return f"F.when({c}.isNull(), F.lit(False)).otherwise({c}.isin({vals}))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        members_repr = repr(self.members)
        return f"F.udf(lambda x: x in {members_repr}, BooleanType())({c})"


class EndsWithPE(PairedExpr):
    """col.endswith(suffix) — null-safe: null → False

    Python UDF:  x is not None and x.endswith(suffix)
    PySpark:     col.isNotNull() & col.endswith(suffix)
    """
    is_bool = True

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        self.suffix = sample_string(1, 2)

        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"({c}.isNotNull() & {c}.endswith('{self.suffix}'))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x is not None and x.endswith('{self.suffix}'), "
            f"BooleanType())({c})"
        )


# ── Value producers (withColumn only) ────────────────────────────────────────

class NumericAbsPE(PairedExpr):
    """abs(col) — null and NaN → null

    Python UDF:  abs(x) if x is not None and not math.isnan(x) else None
    PySpark:     F.when(col.isNotNull() & ~F.isnan(col), F.abs(col))
    """

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['float', 'double']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        if self.col_type == 'double':
            from generator.shape import DoubleColumn
            self.shape = DoubleColumn(name=None, nullable=True)
        else:
            from generator.shape import FloatColumn
            self.shape = FloatColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.when({c}.isNotNull() & ~F.isnan({c}), F.abs({c}))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        ret_type = "DoubleType()" if self.col_type == 'double' else "FloatType()"
        return (
            f"F.udf(lambda x: abs(x) if x is not None and not math.isnan(x) else None, "
            f"{ret_type})({c})"
        )


class StringUpperPE(PairedExpr):
    """upper(col) — null → null

    Python UDF:  x.upper() if x is not None else None
    PySpark:     F.upper(col)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.upper({c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x.upper() if x is not None else None, "
            f"StringType())({c})"
        )


class StringLengthPE(PairedExpr):
    """len(col) — null → null

    Python UDF:  len(x) if x is not None else None
    PySpark:     F.length(col)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import IntColumn
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.length({c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: len(x) if x is not None else None, "
            f"IntegerType())({c})"
        )


class SubstrPE(PairedExpr):
    """substring(col, pos, length) — null → null  (pos is 1-based)

    Python UDF:  x[pos-1 : pos-1+length] if x is not None else None
    PySpark:     F.substring(col, pos, length)   (1-based indexing)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        self.pos    = sample_int(1, 3)
        self.length = sample_int(1, 4)

        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.substring({c}, {self.pos}, {self.length})"

    def emit_python_udf(self, **kwargs):
        c   = self.col.emit_code(**kwargs)
        s   = self.pos - 1
        end = s + self.length
        return (
            f"F.udf(lambda x: x[{s}:{end}] if x is not None else None, "
            f"StringType())({c})"
        )


class CoalescePE(PairedExpr):
    """coalesce(col, default) — replace null with a constant default

    Python UDF:  x if x is not None else default
    PySpark:     F.coalesce(col, F.lit(default))
    """

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['int', 'string']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        if self.col_type == 'int':
            self.default = sample_int(-5, 5)
            from generator.shape import IntColumn
            self.shape = IntColumn(name=None, nullable=True)
        else:
            self.default = sample_string(1, 3)
            from generator.shape import StringColumn
            self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        if self.col_type == 'int':
            return f"F.coalesce({c}, F.lit({self.default}))"
        return f"F.coalesce({c}, F.lit('{self.default}'))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        if self.col_type == 'int':
            return (
                f"F.udf(lambda x: x if x is not None else {self.default}, "
                f"IntegerType())({c})"
            )
        return (
            f"F.udf(lambda x: x if x is not None else '{self.default}', "
            f"StringType())({c})"
        )


class StripPE(PairedExpr):
    """strip(col) — trim leading/trailing whitespace, null → null

    Python UDF:  x.strip() if x is not None else None
    PySpark:     F.trim(col)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.trim({c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x.strip() if x is not None else None, "
            f"StringType())({c})"
        )


# ── New pairs from paper Table 3 and extensions ───────────────────────────────

class SubstringIndexPE(PairedExpr):
    """s.split(delim)[-1] ↔ substring_index(s, delim, -1) — last segment, null→null

    Python UDF:  x.split(delim)[-1] if x is not None else None
    PySpark:     F.substring_index(col, delim, -1)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        self.delim = sample_from(['-', '_', '.', '/'])

        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.substring_index({c}, '{self.delim}', -1)"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x.split('{self.delim}')[-1] if x is not None else None, "
            f"StringType())({c})"
        )


class StripLowerPE(PairedExpr):
    """s.strip().lower() ↔ lower(trim(s)) — null → null

    Python UDF:  x.strip().lower() if x is not None else None
    PySpark:     F.lower(F.trim(col))
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.lower(F.trim({c}))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x.strip().lower() if x is not None else None, "
            f"StringType())({c})"
        )


class StringLowerPE(PairedExpr):
    """s.lower() ↔ lower(s) — null → null

    Python UDF:  x.lower() if x is not None else None
    PySpark:     F.lower(col)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.lower({c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x.lower() if x is not None else None, "
            f"StringType())({c})"
        )


class NumericNegatePE(PairedExpr):
    """-col — negate numeric, null → null, NaN → NaN (passes through)

    Python UDF:  -x if x is not None else None
    PySpark:     F.when(col.isNotNull(), -col)
    """

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['int', 'float', 'double']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        self.col_type = self.col.shape.type
        if self.col_type == 'double':
            from generator.shape import DoubleColumn
            self.shape = DoubleColumn(name=None, nullable=True)
        elif self.col_type == 'float':
            from generator.shape import FloatColumn
            self.shape = FloatColumn(name=None, nullable=True)
        else:
            from generator.shape import IntColumn
            self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.when({c}.isNotNull(), -{c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        if self.col_type == 'double':
            ret_type = "DoubleType()"
        elif self.col_type == 'float':
            ret_type = "FloatType()"
        else:
            ret_type = "IntegerType()"
        return (
            f"F.udf(lambda x: -x if x is not None else None, "
            f"{ret_type})({c})"
        )


class NumericFloorPE(PairedExpr):
    """math.floor(col) — floor of float/double, null/NaN → null

    Python UDF:  int(x) if x is not None and not math.isnan(x) else None
    PySpark:     F.when(col.isNotNull() & ~F.isnan(col), F.floor(col))
    """

    def decide_parameters(self, ctx, from_tables, base_types=None, **kwargs):
        if base_types is None:
            base_types = ['float', 'double']
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=base_types, **kwargs
        )
        from generator.shape import LongColumn
        self.shape = LongColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.when({c}.isNotNull() & ~F.isnan({c}), F.floor({c}))"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: int(x) if x is not None and not math.isnan(x) else None, "
            f"LongType())({c})"
        )


class NumericModPE(PairedExpr):
    """col % mod — integer modulo, null → null

    Python UDF:  x % mod if x is not None else None
    PySpark:     F.when(col.isNotNull(), col % mod)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['int'], **kwargs
        )
        self.mod = sample_int(2, 7)
        from generator.shape import IntColumn
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.when({c}.isNotNull(), {c} % {self.mod})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x % {self.mod} if x is not None else None, "
            f"IntegerType())({c})"
        )


class StringReverseUDFPE(PairedExpr):
    """''.join(reversed(s)) ↔ reverse(s) — null → null

    Python UDF:  x[::-1] if x is not None else None
    PySpark:     F.reverse(col)
    """

    def decide_parameters(self, ctx, from_tables, **kwargs):
        self.col = ColumnRef().decide_parameters(
            ctx, from_tables=from_tables, required_types=['string'], **kwargs
        )
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=True)
        return self

    def emit_pyspark_expr(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return f"F.reverse({c})"

    def emit_python_udf(self, **kwargs):
        c = self.col.emit_code(**kwargs)
        return (
            f"F.udf(lambda x: x[::-1] if x is not None else None, "
            f"StringType())({c})"
        )


# ── Agent-friendly adapter ────────────────────────────────────────────────────

class SimplePairedExpr(PairedExpr):
    """
    Agent-friendly PairedExpr adapter. Hides ColumnRef/ctx from the agent.

    SLOTS (class-level):
        col_types   : list  One entry per input column, e.g. ["int"] or ["string","int","int"].
                            Supported types: 'int' | 'float' | 'double' | 'string'
        is_bool     : bool  True if expression returns a boolean column.
        output_type : str   Output type ('' = use col_types[0]).
                            Set when output differs, e.g. 'int' for string→int.
                            Ignored when is_bool=True.

    AGENT IMPLEMENTS:
        decide_constants(self)                       OPTIONAL — sample constants here
        emit_pyspark_str(self, *cols: str) -> str    each col is like "F.col('xyz')"
        emit_udf_str(self, *cols: str) -> str        must end with (col1) or (col1, col2, ...)

    Framework auto-calls decide_parameters(ctx, from_tables) → resolves one ColumnRef per entry
    in col_types, then passes their string representations to emit_pyspark_str / emit_udf_str.
    """
    col_types:   list = ["int"]
    is_bool:     bool = False
    output_type: str  = ""

    def decide_parameters(self, ctx, from_tables, **kwargs):
        types = self.col_types if self.col_types else ["int"]
        self._resolved_cols = [
            ColumnRef().decide_parameters(
                ctx, from_tables=from_tables, required_types=[t], **kwargs
            )
            for t in types
        ]
        from generator.shape import (BoolColumn, IntColumn, FloatColumn,
                                     DoubleColumn, StringColumn, DateColumn)
        shape_map = {
            "int":    IntColumn,
            "long":   IntColumn,
            "float":  FloatColumn,
            "double": DoubleColumn,
            "string": StringColumn,
            "date":   DateColumn,
        }
        # Normalize PySpark type-constructor strings (e.g. "IntegerType()") to
        # simple identifiers.  LLMs sometimes write the constructor form by
        # analogy with emit_udf_str usage; we accept both rather than failing.
        _norm = {
            "integertype()": "int", "integertype": "int",
            "longtype()":    "long", "longtype":   "long",
            "floattype()":   "float", "floattype": "float",
            "doubletype()":  "double", "doubletype": "double",
            "stringtype()":  "string", "stringtype": "string",
            "booleantype()": "bool", "booleantype": "bool",
            "datetype()":    "date", "datetype":    "date",
        }
        if self.is_bool:
            self.shape = BoolColumn(name=None, nullable=True)
        else:
            eff = self.output_type if self.output_type else types[0]
            eff = _norm.get(eff.lower(), eff)
            if eff == "bool":
                self.shape = BoolColumn(name=None, nullable=True)
            else:
                self.shape = shape_map[eff](name=None, nullable=True)
        self.decide_constants()
        return self

    def decide_constants(self):
        pass

    def emit_pyspark_expr(self, **kwargs) -> str:
        return self.emit_pyspark_str(*[c.emit_code(**kwargs) for c in self._resolved_cols])

    def emit_python_udf(self, **kwargs) -> str:
        return self.emit_udf_str(*[c.emit_code(**kwargs) for c in self._resolved_cols])

    def emit_pyspark_str(self, *cols: str) -> str:
        raise NotImplementedError

    def emit_udf_str(self, *cols: str) -> str:
        raise NotImplementedError


# ── Registry ──────────────────────────────────────────────────────────────────

# Bool-valued PairedExprs — can be used in filter() OR withColumn()
BOOL_PRED_MAP: dict = {
    "NumericGreaterThan": NumericGreaterThanPE,
    "Between":            BetweenPE,
    "StartsWith":         StartsWithPE,
    "Contains":           ContainsPE,
    "Membership":         MembershipPE,
    "EndsWith":           EndsWithPE,
}

# Non-bool PairedExprs — withColumn() only
WITHCOL_PRED_MAP: dict = {
    "NumericAbs":        NumericAbsPE,
    "StringUpper":       StringUpperPE,
    "StringLength":      StringLengthPE,
    "Substr":            SubstrPE,
    "Coalesce":          CoalescePE,
    "Strip":             StripPE,
    "SubstringIndex":    SubstringIndexPE,
    "StripLower":        StripLowerPE,
    "StringLower":       StringLowerPE,
    "NumericNegate":     NumericNegatePE,
    "NumericFloor":      NumericFloorPE,
    "NumericMod":        NumericModPE,
    "StringReverseUDF":  StringReverseUDFPE,
}

PRED_REGISTRY: dict = {**BOOL_PRED_MAP, **WITHCOL_PRED_MAP}
BOOL_PRED_NAMES: set = set(BOOL_PRED_MAP.keys())
ALL_PRED_NAMES: list = list(PRED_REGISTRY.keys())


def make_paired_expr(name: str) -> 'PairedExpr':
    """Instantiate a PairedExpr by registry name (parameters NOT yet decided)."""
    if name not in PRED_REGISTRY:
        raise GenerationError(
            f"Unknown PairedExpr '{name}'. Available: {ALL_PRED_NAMES}"
        )
    return PRED_REGISTRY[name]()
