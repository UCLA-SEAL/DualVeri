from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_subset, sample_from, sample_int, sample_string, sample_bool, sample_float
from generator.shape import IntColumn, StringColumn, FloatColumn, DoubleColumn, BoolColumn
from dataclasses import dataclass, replace
from typing import List, Dict
from error.Error import GenerationError


@dataclass
class FillOp(UnaryDataFrameOp):
    """Fill null values in selected columns with literal values."""

    def __post_init__(self):
        self.fill_values: Dict[str, str] = {}  # Map from column name to fill value code
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'FillOp':
        table = ctx.table_shape.get(self.father_df)

        # Get referencable columns and filter by nullable, excluding complex types
        referencable_columns = ctx.get_all_referencable_columns([self.father_df])
        # Fill only supports primitive types (not array, struct, etc.)
        nullable_columns = [col for col in referencable_columns
                           if getattr(col, 'nullable', False) and col.type not in ('array', 'struct', 'map')]

        if not nullable_columns:
            raise GenerationError(f"Table {self.father_df} has no nullable referencable primitive columns to fill")

        # Randomly select 1-3 columns to fill
        num_to_fill = sample_int(1, min(3, len(nullable_columns)))
        columns_to_fill = sample_subset(nullable_columns, num_to_fill, replace=False)

        # Generate appropriate fill values for each selected column
        for col in columns_to_fill:
            fill_value = self._generate_fill_value(col)
            self.fill_values[col.name] = fill_value

        # Output shape is the same as input (fill doesn't change structure),
        # but filled columns get a new internal id in Spark's plan, so their
        # alias qualifier becomes invalid for downstream ops.
        self.output_shape = table.copy()
        filled_names = set(self.fill_values.keys())
        self.output_shape.columns = [
            replace(col, qualifier=None) if col.name in filled_names else col
            for col in self.output_shape.columns
        ]
        return self

    def _generate_fill_value(self, col) -> str:
        """Generate a type-appropriate fill value for the column."""
        col_type = col.type

        if col_type == "int":
            return str(sample_int(-100, 100))
        elif col_type == "string":
            return f"'{sample_string(2, 5)}'"
        elif col_type == "float" or col_type == "double":
            return str(sample_float(-100.0, 100.0))
        elif col_type == "bool":
            return "True" if sample_bool() else "False"
        else:
            raise GenerationError(f"Unsupported column type for filling: {col_type}")

    def emit_code(self, **kwargs) -> str:
        if not self.fill_values:
            return self.father_df

        code = self.father_df
        for col_name, fill_value in self.fill_values.items():
            code = f"{code}.fillna({fill_value}, subset=['{col_name}'])"

        return code

    @property
    def op_name(self) -> str:
        return "FillOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, FloatColumn

    columns = [
        IntColumn(name="id", nullable=True),
        StringColumn(name="name", nullable=False),
        FloatColumn(name="salary", nullable=True),
    ]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    fill_op = FillOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", fill_op.emit_code())
    print("Fill Values:", fill_op.fill_values)
    print("Output Shape:", [(col.name, type(col).__name__) for col in fill_op.output_shape.columns])
    print("Test OK")
