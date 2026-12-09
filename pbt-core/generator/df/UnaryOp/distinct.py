from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from dataclasses import dataclass

@dataclass
class DistinctOp(UnaryDataFrameOp):
    def __post_init__(self):
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'DistinctOp':
        self.output_shape = ctx.table_shape.get(self.father_df)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"{self.father_df}.distinct()"

    def emit_code_flink(self, **kwargs) -> str:
        return f"{self.father_df}.distinct()"

    @property
    def op_name(self) -> str:
        return "DistinctOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    distinct_op = DistinctOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", distinct_op.emit_code())
    print("Output Shape:", distinct_op.output_shape)
    print("Test OK")
