from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.expr.factory import ExprFactory
from generator.util import sample_from
from dataclasses import dataclass

@dataclass
class FilterOp(UnaryDataFrameOp):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'FilterOp':
        self.output_shape = ctx.table_shape.get(self.father_df)
        self.condition = ctx.expr_factory_cls(required_types=['bool']).get_expr(ctx=ctx, from_tables=[self.father_df], **kwargs)
        return self

    def emit_code(self, **kwargs) -> str:
        condition = self.condition.emit_code(**kwargs)
        return f"{self.father_df}.filter({condition})"

    def emit_code_flink(self, **kwargs) -> str:
        condition = self.condition.emit_code_flink(**kwargs)
        return f"{self.father_df}.filter({condition})"

    @property
    def op_name(self) -> str:
        return "FilterOp"