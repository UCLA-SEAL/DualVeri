"""WindowOp: adds a window-aggregated column via W.partitionBy(...).

Only partition-level aggregations (no orderBy) are used to ensure deterministic
results — row-order-dependent window functions (rank, lag, lead) are excluded.
"""

from dataclasses import dataclass, replace
from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_int, sample_from_with_weights, sample_column_name, sample_subset
from generator.shape import Table
from generator.function.WindowFunc import WINDOW_FUNC_CHOICES
from error.Error import GenerationError

# Partition columns must be discrete types (same rule as groupBy)
_PARTITION_TYPES = ['int', 'string', 'bool']


@dataclass
class WindowOp(UnaryDataFrameOp):

    def __post_init__(self):
        self.partition_columns = []  # list of column names
        self.window_func = None
        self.out_col_name = None
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'WindowOp':
        table = ctx.table_shape.get(self.father_df)

        # 1. Sample partition columns
        valid_part_cols = ctx.get_all_referencable_columns(
            [self.father_df], required_types=_PARTITION_TYPES)
        valid_part_cols = [c for c in valid_part_cols if c.name is not None]
        if not valid_part_cols:
            raise GenerationError(
                f"No partition columns (int/string/bool) in {self.father_df} for WindowOp")

        num_parts = sample_int(1, min(2, len(valid_part_cols)))
        chosen_parts = sample_subset(valid_part_cols, num_parts, replace=False)
        self.partition_columns = [c.name for c in chosen_parts]

        # 2. Sample window function (retry across classes on failure)
        choices = list(WINDOW_FUNC_CHOICES)
        last_err = None
        for _ in range(8):
            wf_class = sample_from_with_weights(choices)
            try:
                wf = wf_class()
                wf.decide_parameters(ctx=ctx, father_df=self.father_df, **kwargs)
                self.window_func = wf
                break
            except GenerationError as e:
                last_err = e
        if self.window_func is None:
            raise GenerationError(
                f"Could not generate window function for {self.father_df}: {last_err}")

        # 3. Output column name (avoid collision)
        existing_names = {c.name for c in table.columns if c.name}
        self.out_col_name = sample_column_name()
        while self.out_col_name in existing_names:
            self.out_col_name = sample_column_name()

        # 4. Build output_shape: input columns + new window column
        out_col = replace(
            self.window_func.output_column, name=self.out_col_name, qualifier=None)
        new_columns = [replace(c, qualifier=None) for c in table.columns] + [out_col]
        self.output_shape = Table(columns=new_columns)
        return self

    def emit_code(self, **kwargs) -> str:
        quoted_parts = ", ".join(f"'{c}'" for c in self.partition_columns)
        wf_code = self.window_func.emit_code()
        return (f"{self.father_df}.withColumn('{self.out_col_name}', "
                f"{wf_code}.over(W.partitionBy({quoted_parts})))")

    @property
    def op_name(self) -> str:
        return "WindowOp"


if __name__ == "__main__":
    import random
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, DoubleColumn

    random.seed(42)
    columns = [
        IntColumn(name="id"),
        StringColumn(name="cat"),
        DoubleColumn(name="val"),
    ]
    ctx = GenContext(table_shape={"df1": Table(columns=columns)})
    op = WindowOp(father_df="df1").decide_parameters(ctx=ctx)
    print(op.emit_code())
    print("Output cols:", [(c.name, type(c).__name__) for c in op.output_shape.columns])
    print("WindowOp OK")
