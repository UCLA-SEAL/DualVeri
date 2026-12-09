from dataclasses import dataclass
from typing import List

from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_subset, sample_bool


@dataclass
class DropOp(UnaryDataFrameOp):
	"""Drop columns from a DataFrame.

	Note: Unlike other operations that only work with referencable columns,
	drop() can drop columns by name including ambiguous/conflicting ones,
	so we don't filter by referencable status. The drop() call will match
	and remove all columns (both referencable and non-referencable) with
	matching names.
	"""
	def __post_init__(self):
		self.drop_columns: List[str] = []
		self.output_shape = None

	def _all_column_names(self, ctx: GenContext) -> set:
		names = set()
		for table in ctx.table_shape.values():
			names.update({col.name for col in table.columns if col.name is not None})
		return names

	def _current_table_column_names(self, ctx: GenContext) -> set:
		table = ctx.table_shape.get(self.father_df)
		return {col.name for col in table.columns if col.name is not None}

	def decide_parameters(self, ctx: GenContext, **kwargs) -> "DropOp":
		table = ctx.table_shape.get(self.father_df)

		# 50% probability: use existing columns from current table
		# 50% probability: use all columns from all tables (may include non-existent columns)
		if sample_bool():
			self.drop_columns = sample_subset(self._current_table_column_names(ctx))
		else:
			self.drop_columns = sample_subset(self._all_column_names(ctx))

		self.output_shape = table.drop_columns(self.drop_columns)
		return self

	def emit_code(self, **kwargs) -> str:
		quoted_cols = ", ".join([f"'{col}'" for col in self.drop_columns])
		return f"{self.father_df}.drop({quoted_cols})"

	def emit_code_flink(self, **kwargs) -> str:
		col_refs = ", ".join([f"T.col('{col}')" for col in self.drop_columns])
		return f"{self.father_df}.drop_columns({col_refs})"

	@property
	def op_name(self) -> str:
		return "DropOp"
