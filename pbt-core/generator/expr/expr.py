from typing import List, Optional, TYPE_CHECKING
from generator.program.GenContext import GenContext
from generator.util import sample_string, sample_int, sample_float, sample_bool

if TYPE_CHECKING:
    from generator.shape import Column

class Expr:
    """Base class for all expressions. Each expression should have a shape field representing its output column type."""
    def __post_init__(self):
        self.shape: Optional['Column'] = None  # Output column shape, set by decide_parameters

    def decide_parameters(self, ctx: GenContext, **kwargs):
        raise NotImplementedError("Subclasses must implement this method")
    def emit_code(self, **kwargs) -> str:
        raise NotImplementedError("Subclasses must implement this method")
    def is_ok(self, ctx: GenContext, **kwargs) -> bool:
        return True

    @property
    def version(self) -> str:
        """Minimum PySpark version required for this expression. Override in subclasses."""
        return "1.0"

    def is_supported(self, ctx_version: str) -> bool:
        """Return True if ctx_version satisfies this expression's minimum version requirement."""
        if not ctx_version or not ctx_version[0].isdigit():
            # Non-Spark backend (e.g. 'flink'): factory controls what's available.
            return True
        def parse(v: str):
            parts = tuple(int(x) for x in v.split('.'))
            return parts

        v1 = parse(ctx_version)
        v2 = parse(self.version)
        n = max(len(v1), len(v2))
        v1 = v1 + (0,) * (n - len(v1))
        v2 = v2 + (0,) * (n - len(v2))
        return v1 >= v2

    def emit_code_flink(self, **kwargs) -> str:
        raise NotImplementedError(f"{type(self).__name__} does not support Flink backend")

class NumericExpr(Expr):
    pass

class IntExpr(NumericExpr):
    pass

class FloatExpr(NumericExpr):
    pass

class BoolExpr(Expr):
    pass

class StringExpr(Expr):
    pass

class StringLiteral(StringExpr):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'StringLiteral':
        self.string_value = sample_string()
        from generator.shape import StringColumn
        self.shape = StringColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.lit('{self.string_value}')"

    def emit_code_flink(self, **kwargs) -> str:
        return f"T.lit('{self.string_value}')"

class IntLiteral(IntExpr):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'IntLiteral':
        self.integer_value = sample_int()
        from generator.shape import IntColumn
        self.shape = IntColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.lit({self.integer_value})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"T.lit({self.integer_value})"

class FloatLiteral(FloatExpr):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'FloatLiteral':
        self.float_value = sample_float()
        from generator.shape import FloatColumn
        self.shape = FloatColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.lit({self.float_value})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"T.lit({self.float_value})"

class BoolLiteral(BoolExpr):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'BoolLiteral':
        self.bool_value = sample_bool()
        from generator.shape import BoolColumn
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return "F.lit(True)" if self.bool_value else "F.lit(False)"

    def emit_code_flink(self, **kwargs) -> str:
        return "T.lit(True)" if self.bool_value else "T.lit(False)"


class GeneratorExpr(Expr):
    """Base class for generator expressions that produce/transform columns.

    Generator expressions are different from regular expressions as they may
    change the number of rows (e.g., explode) or have row-level effects.
    """
    pass
