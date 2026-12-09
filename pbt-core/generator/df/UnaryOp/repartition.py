from dataclasses import dataclass
from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_int


@dataclass
class RepartitionOp(UnaryDataFrameOp):

    def __post_init__(self):
        self.n = None
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'RepartitionOp':
        table = ctx.table_shape.get(self.father_df)
        self.n = sample_int(1, 4)
        self.output_shape = table.copy()
        return self

    def emit_code(self, **kwargs) -> str:
        return f"{self.father_df}.repartition({self.n})"

    @property
    def op_name(self) -> str:
        return "RepartitionOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    columns = [IntColumn(name="id"), StringColumn(name="val")]
    ctx = GenContext(table_shape={"df1": Table(columns=columns)})
    op = RepartitionOp(father_df="df1").decide_parameters(ctx=ctx)
    print(op.emit_code())
    assert op.n in range(1, 5)
    print("RepartitionOp OK")
