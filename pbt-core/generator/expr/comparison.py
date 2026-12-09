from __future__ import annotations
from typing import TYPE_CHECKING, List
from generator.program.GenContext import GenContext
from generator.expr.expr import BoolExpr
from generator.util import sample_from

if TYPE_CHECKING:
    from generator.expr.factory import ExprFactory

class ComparisonExpr(BoolExpr):
    COMP_OP = [
        "==", "!=", "<", "<=", ">", ">="
    ]
    def decide_parameters(self, ctx: GenContext, from_tables: List[str], left_types: List[str] = None, right_types: List[str] = None, **kwargs) -> 'ComparisonExpr':
        from generator.expr.factory import ExprFactory
        from generator.shape import BoolColumn

        if left_types is None:
            left_types = ['int', 'float', 'double']
        if right_types is None:
            right_types = ['int', 'float', 'double']

        left_factory = ctx.expr_factory_cls(required_types=left_types)
        right_factory = ctx.expr_factory_cls(required_types=right_types)

        self.left_expr = left_factory.get_expr(ctx=ctx, from_tables=from_tables, **kwargs)
        self.right_expr = right_factory.get_expr(ctx=ctx, from_tables=from_tables, **kwargs)
        self.comp_op = sample_from(self.COMP_OP)

        # Set shape to BoolColumn (comparison always returns bool)
        self.shape = BoolColumn(name=None, nullable=False)

        return self

    def emit_code(self, **kwargs) -> str:
        left_code = self.left_expr.emit_code(**kwargs)
        right_code = self.right_expr.emit_code(**kwargs)
        return f"({left_code} {self.comp_op} {right_code})"

    def emit_code_flink(self, **kwargs) -> str:
        left_code = self.left_expr.emit_code_flink(**kwargs)
        right_code = self.right_expr.emit_code_flink(**kwargs)
        return f"({left_code} {self.comp_op} {right_code})"
    