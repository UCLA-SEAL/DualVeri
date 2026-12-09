from dataclasses import dataclass, replace
from typing import List, Optional

from matplotlib.table import Table

from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_string, sample_subset, sample_int, sample_bool, sample_column_name
from generator.function.AggregateFunc import AggregateFuncFactory
from generator.shape import IntColumn, StringColumn, BoolColumn
from error.Error import GenerationError


@dataclass
class GroupByAggOp(UnaryDataFrameOp):

	def __post_init__(self):
		self.group_by_columns: List[str] = []  # Column names for groupBy
		self.agg_expr = None
		self.output_shape = None
		self.agg_output_alias: Optional[str] = None  # Alias for agg output column (if active_renaming)

	def _get_valid_groupby_columns(self, ctx: GenContext) -> List[str]:
		"""Get columns suitable for groupBy (int, string, bool only)"""
		table = ctx.table_shape.get(self.father_df)
		valid_cols = []
		for col in table.columns:
			if col.name is None:
				continue
			col_type_name = type(col).__name__
			if col_type_name in ['IntColumn', 'StringColumn', 'BoolColumn']:
				valid_cols.append(col.name)
		return valid_cols

	def decide_parameters(self, ctx: GenContext, **kwargs) -> "GroupByAggOp":
		table = ctx.table_shape.get(self.father_df)

		# Get valid columns for groupBy
		valid_groupby_cols = self._get_valid_groupby_columns(ctx)

		if not valid_groupby_cols:
			raise GenerationError(
				f"Table {self.father_df} has no valid columns for groupBy "
				f"(only int, string, bool are supported)"
			)

		# Randomly select 1 to min(3, num_valid_cols) columns for groupBy
		num_groupby_cols = sample_int(1, min(3, len(valid_groupby_cols)))
		self.group_by_columns = list(sample_subset(valid_groupby_cols, num_groupby_cols, replace=False))

		# Generate agg expression
		self.agg_expr = ctx.agg_factory_cls().get_expr(ctx=ctx, base_df=self.father_df, **kwargs)
		assert self.agg_expr.output_column is not None, "Agg expression must have output column defined."

		# Build output shape: groupBy columns + agg result column
		new_columns = []

		# Add groupBy columns to output
		for col_name in self.group_by_columns:
			for col in table.columns:
				if col.name == col_name:
					new_columns.append(col)
					break

		# Handle agg result column with active renaming
		agg_output_col = self.agg_expr.output_column

		if ctx.allow_active_renaming:
			# Generate an alias for the agg output column and clear qualifier
			self.agg_output_alias = sample_column_name(min_length=4, max_length=8)
			agg_output_col = replace(agg_output_col, name=self.agg_output_alias, qualifier=None)

		# Add agg result column
		new_columns.append(agg_output_col)

		self.output_shape = table.copy()
		self.output_shape.columns = new_columns
		return self

	def emit_code(self, **kwargs) -> str:
		# Generate groupBy clause
		quoted_cols = ", ".join([f"'{col}'" for col in self.group_by_columns])
		agg_expr_code = self.agg_expr.emit_code(**kwargs)

		# Apply alias if active renaming was used
		if self.agg_output_alias:
			agg_expr_code = f"{agg_expr_code}.alias('{self.agg_output_alias}')"

		return f"{self.father_df}.groupBy({quoted_cols}).agg({agg_expr_code})"

	def emit_code_flink(self, **kwargs) -> str:
		# Flink: group_by().select() — keys must be re-selected explicitly
		group_exprs = ", ".join([f"T.col('{col}')" for col in self.group_by_columns])
		agg_expr_code = self.agg_expr.emit_code_flink(**kwargs)
		if self.agg_output_alias:
			agg_expr_code = f"({agg_expr_code}).alias('{self.agg_output_alias}')"
		select_exprs = ", ".join(
			[f"T.col('{col}')" for col in self.group_by_columns] + [agg_expr_code]
		)
		return f"{self.father_df}.group_by({group_exprs}).select({select_exprs})"

	@property
	def op_name(self) -> str:
		return "GroupByAggOp"

if __name__ == "__main__":
	from generator.program.GenContext import GenContext
	from generator.shape import Table, Column, IntColumn, StringColumn

    # Example usage and test
	columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False), IntColumn(name="count", nullable=False)]
	table = Table(columns=columns, qualifier="original_table")
	ctx = GenContext(table_shape={"df1": table})
	groupby_agg_op = GroupByAggOp(father_df="df1").decide_parameters(ctx=ctx)
	print(groupby_agg_op.emit_code(ctx=ctx))
	print("GroupBy Columns:", groupby_agg_op.group_by_columns)
	print("Output Shape Columns:", [(col.name, type(col).__name__) for col in groupby_agg_op.output_shape.columns])
