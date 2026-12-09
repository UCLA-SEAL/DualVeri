from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_subset, sample_int, sample_bool
from dataclasses import dataclass
from typing import List, Optional
from error.Error import GenerationError

@dataclass
class DropDuplicatesOp(UnaryDataFrameOp):
    """Drop duplicate rows based on subset of columns or all columns."""

    def __post_init__(self):
        self.drop_subset: Optional[List[str]] = None
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'DropDuplicatesOp':
        table = ctx.table_shape.get(self.father_df)

        # Get referencable column names (excludes columns with name=None)
        referencable_columns = ctx.get_all_referencable_columns([self.father_df])
        all_column_names = {col.name for col in referencable_columns if col.name is not None}

        if not all_column_names:
            raise GenerationError(f"Table {self.father_df} has no referencable columns")

        # Decide whether to drop duplicates on all columns or subset
        #use_all_cols = sample_bool()
        use_all_cols = True
        if use_all_cols:
            self.drop_subset = None  # dropDuplicates with no arguments uses all columns
        else:
            # Select subset of columns
            num_cols = sample_int(1, min(3, len(all_column_names)))
            self.drop_subset = list(sample_subset(all_column_names, num_cols, replace=False))

        # Preserve schema
        self.output_shape = table.copy()
        return self

    def emit_code(self, **kwargs) -> str:
        if self.drop_subset is None:
            return f"{self.father_df}.dropDuplicates()"
        else:
            cols_str = ", ".join([f"'{col}'" for col in self.drop_subset])
            return f"{self.father_df}.dropDuplicates([{cols_str}])"

    @property
    def op_name(self) -> str:
        return "DropDuplicatesOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    drop_dup_op = DropDuplicatesOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", drop_dup_op.emit_code())
    print("Drop Subset:", drop_dup_op.drop_subset)
    print("Test OK")
