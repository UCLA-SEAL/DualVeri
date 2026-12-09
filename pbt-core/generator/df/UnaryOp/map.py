from dataclasses import dataclass

from matplotlib.table import Table

from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_string
from generator.function.AggregateFunc import AggregateFuncFactory


@dataclass
class MapOp(UnaryDataFrameOp):

	def __post_init__(self):
		self.agg_expr = None
		self.output_shape = None
	
	def decide_parameters(self, **kwargs) -> "MapOp":
		raise NotImplementedError("MapOp decide_parameters not implemented yet.")

	def emit_code(self, **kwargs) -> str:
		raise NotImplementedError("MapOp emit_code not implemented yet.")

	@property
	def op_name(self) -> str:
		return "MapOp"

if __name__ == "__main__":
	from generator.program.GenContext import GenContext
	from generator.shape import Table, Column, IntColumn, StringColumn
	
    # Example usage and test
	columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
	table = Table(columns=columns, qualifier="original_table")
	ctx = GenContext(table_shape={"df1": table})
	map_op = MapOp(father_df="df1").decide_parameters(ctx=ctx)
	print(map_op.emit_code(ctx=ctx))
	print("Output Shape Columns:", [(col.name, col.type) for col in agg_op.output_shape.columns])