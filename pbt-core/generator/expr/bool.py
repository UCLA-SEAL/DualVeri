"""
Boolean combinator expressions: Not, And, Or.

These are general-purpose bool→bool expressions that compose any boolean
sub-expressions.  They live here (not in PredicateFunc) because they are
not predicate functions that inspect columns — they are structural
combinators over arbitrary bool expressions.
"""

from typing import List, TYPE_CHECKING
from generator.expr.expr import BoolExpr
from generator.program.GenContext import GenContext

if TYPE_CHECKING:
    pass


class NotExpr(BoolExpr):
    """~expr  — logical negation of a bool expression."""

    def __init__(self):
        self.pred  = None
        self.shape = None

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          rem_depth: int = 3, **kwargs) -> 'NotExpr':
        from generator.expr.factory import ExprFactory
        from generator.shape import BoolColumn
        self.pred  = ctx.expr_factory_cls(['bool']).get_expr(
            ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **kwargs
        )
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"~({self.pred.emit_code(**kwargs)})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"~({self.pred.emit_code_flink(**kwargs)})"


class AndExpr(BoolExpr):
    """(expr1) & (expr2)  — logical conjunction of two bool expressions."""

    def __init__(self):
        self.left  = None
        self.right = None
        self.shape = None

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          rem_depth: int = 3, **kwargs) -> 'AndExpr':
        from generator.expr.factory import ExprFactory
        from generator.shape import BoolColumn
        self.left  = ctx.expr_factory_cls(['bool']).get_expr(
            ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **kwargs
        )
        self.right = ctx.expr_factory_cls(['bool']).get_expr(
            ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **kwargs
        )
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"({self.left.emit_code(**kwargs)}) & ({self.right.emit_code(**kwargs)})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.left.emit_code_flink(**kwargs)}) & ({self.right.emit_code_flink(**kwargs)})"


class OrExpr(BoolExpr):
    """(expr1) | (expr2)  — logical disjunction of two bool expressions."""

    def __init__(self):
        self.left  = None
        self.right = None
        self.shape = None

    def decide_parameters(self, ctx: GenContext, from_tables: List[str],
                          rem_depth: int = 3, **kwargs) -> 'OrExpr':
        from generator.expr.factory import ExprFactory
        from generator.shape import BoolColumn
        self.left  = ctx.expr_factory_cls(['bool']).get_expr(
            ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **kwargs
        )
        self.right = ctx.expr_factory_cls(['bool']).get_expr(
            ctx=ctx, from_tables=from_tables, rem_depth=rem_depth, **kwargs
        )
        self.shape = BoolColumn(name=None, nullable=False)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"({self.left.emit_code(**kwargs)}) | ({self.right.emit_code(**kwargs)})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.left.emit_code_flink(**kwargs)}) | ({self.right.emit_code_flink(**kwargs)})"
