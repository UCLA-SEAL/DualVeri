from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_subset, sample_int, sample_column_name
from dataclasses import dataclass
from typing import Dict
from error.Error import GenerationError

@dataclass
class RenameOp(UnaryDataFrameOp):
    """Rename one or more columns."""

    def __post_init__(self):
        self.rename_map: Dict[str, str] = {}
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'RenameOp':
        table = ctx.table_shape.get(self.father_df)

        # Get referencable column names only (exclude columns with name=None)
        referencable_columns = ctx.get_all_referencable_columns([self.father_df])
        all_column_names = {col.name for col in referencable_columns if col.name is not None}

        if not all_column_names:
            raise GenerationError(f"Table {self.father_df} has no referencable columns")

        # Select 1 to min(3, num_columns) columns to rename
        num_renames = sample_int(1, min(3, len(all_column_names)))
        cols_to_rename = sample_subset(all_column_names, num_renames, replace=False)

        # Generate new names for selected columns
        used_names = set(all_column_names)
        for old_name in cols_to_rename:
            new_name = sample_column_name(min_length=3, max_length=8)
            while new_name in used_names or new_name in self.rename_map.values():
                new_name = sample_column_name(min_length=3, max_length=8)
            self.rename_map[old_name] = new_name
            used_names.add(new_name)

        # Update output shape with renamed columns
        from dataclasses import replace
        new_columns = []
        for col in table.columns:
            if col.name in self.rename_map:
                # Clear qualifier: after withColumnRenamed, the new name is not part
                # of the original alias scope, so qualifier.newname won't resolve.
                new_col = replace(col, name=self.rename_map[col.name], qualifier=None)
                new_columns.append(new_col)
            else:
                new_columns.append(replace(col))

        self.output_shape = table.copy()
        self.output_shape.columns = new_columns
        return self

    def emit_code(self, **kwargs) -> str:
        # PySpark supports chaining withColumnRenamed or using a rename dict
        # We'll use chaining withColumnRenamed for clarity
        code = self.father_df
        for old_name, new_name in self.rename_map.items():
            code = f"{code}.withColumnRenamed('{old_name}', '{new_name}')"
        return code

    def emit_code_flink(self, **kwargs) -> str:
        rename_specs = ", ".join(
            [f"T.col('{old}').alias('{new}')" for old, new in self.rename_map.items()]
        )
        return f"{self.father_df}.rename_columns({rename_specs})"

    @property
    def op_name(self) -> str:
        return "RenameOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    rename_op = RenameOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", rename_op.emit_code())
    print("Rename Map:", rename_op.rename_map)
    print("Output Shape:", [(col.name, type(col).__name__) for col in rename_op.output_shape.columns])
    print("Test OK")
