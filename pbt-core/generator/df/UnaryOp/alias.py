from dataclasses import dataclass, replace

from generator.shape import Table

from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_column_name


@dataclass
class AliasOp(UnaryDataFrameOp):

	MAX_RETRIES = 5

	def __post_init__(self):
		self.alias_name = None
		self.output_shape = None

	def _get_used_alias(self, ctx: GenContext) -> set:
		used_aliases = set()
		for _, table in ctx.table_shape.items():
			if table.qualifier:
				used_aliases.add(table.qualifier)
		return used_aliases

	def _get_alias_table(self, ctx: GenContext, base_shape: Table) -> Table:
		new_columns = [
			replace(column, qualifier=self.alias_name)
			for column in base_shape.columns
		]
		return Table(columns=new_columns, qualifier=self.alias_name, name=None)

	def is_ok(self, ctx: GenContext) -> bool:
		used_aliases = self._get_used_alias(ctx)
		return self.alias_name not in used_aliases
	
	def decide_parameters(self, ctx: GenContext, **kwargs) -> "AliasOp":
		base_shape = ctx.table_shape.get(self.father_df)
		used_aliases = self._get_used_alias(ctx)
		self.alias_name = sample_column_name(min_length=3, max_length=6)
		while self.alias_name in used_aliases:
			self.alias_name = sample_column_name(min_length=3, max_length=6)

		self.output_shape = self._get_alias_table(ctx, base_shape)
		return self

	def emit_code(self, **kwargs) -> str:
		return f"{self.father_df}.alias('{self.alias_name}')"

	@property
	def op_name(self) -> str:
		return "AliasOp"

if __name__ == "__main__":
	from generator.program.GenContext import GenContext
	from generator.shape import Table, Column, IntColumn, StringColumn

	# Example usage and test
	columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
	table = Table(columns=columns, qualifier="original_table")
	ctx = GenContext(table_shape={"df1": table})

	alias_op = AliasOp(father_df="df1").decide_parameters(ctx)
	print("Alias Name:", alias_op.alias_name)
	print("Emitted Code:", alias_op.emit_code())
	print("Output Shape Qualifier:", alias_op.output_shape.qualifier)