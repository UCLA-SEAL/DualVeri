from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_from
from dataclasses import dataclass

@dataclass
class CacheOp(UnaryDataFrameOp):
    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'CacheOp':
        self.output_shape = ctx.table_shape.get(self.father_df)
        return self

    def is_ok(self, ctx: GenContext) -> bool:
        # Caching is always okay
        return True

    def emit_code(self, **kwargs) -> str:
        return f"{self.father_df}.cache()"

    @property
    def op_name(self) -> str:
        return "CacheOp"