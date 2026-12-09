from __future__ import annotations
from typing import TYPE_CHECKING
from generator.program.GenContext import GenContext
from generator.expr.expr import NumericExpr
from generator.util import sample_from

if TYPE_CHECKING:
    from generator.expr.factory import ExprFactory
    
class ArithBinaryExpr(NumericExpr):
    ARITH_OP = [
        "+", "-", "*", #"/", "%",
    ]
    # from_tables is passed in kwargs, rem_depth is passed in kwargs (optional)
    def decide_parameters(self, ctx: GenContext, left_factory: 'ExprFactory', right_factory: 'ExprFactory', arith_ops: list = None, **kwargs) -> 'ArithBinaryExpr':
        self.left_expr = left_factory.get_expr(ctx=ctx, **kwargs)
        self.right_expr = right_factory.get_expr(ctx=ctx, **kwargs)
        self.arith_op = sample_from(self.ARITH_OP if arith_ops is None else arith_ops)

        # Set shape to the left expression's shape (arithmetic operations preserve left operand type)
        self.shape = self.left_expr.shape

        return self
    
    def emit_code(self, **kwargs) -> str:
        left_code = self.left_expr.emit_code(**kwargs)
        right_code = self.right_expr.emit_code(**kwargs)
        return f"({left_code} {self.arith_op} {right_code})"

    def emit_code_flink(self, **kwargs) -> str:
        left_code = self.left_expr.emit_code_flink(**kwargs)
        right_code = self.right_expr.emit_code_flink(**kwargs)
        return f"({left_code} {self.arith_op} {right_code})"

if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.expr.factory import ExprFactory
    ctx = GenContext()
    factory = ExprFactory(required_types=['int'])
    for idx in range(100):
        expr = ArithBinaryExpr().decide_parameters(
            ctx=ctx, from_tables=[], left_factory=factory, right_factory=factory
        )
        print(expr.emit_code())