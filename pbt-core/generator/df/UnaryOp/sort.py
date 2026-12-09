from generator.df.DataFrameOp import UnaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_from, sample_int
from generator.expr.columnref import ColumnRef
from dataclasses import dataclass
from typing import List
from error.Error import GenerationError

# Only primitive types are safely orderable across all Spark versions.
# array/struct/map are not universally sortable (esp. in Spark 2.x).
# float/double excluded: NaN ordering is non-deterministic in Spark
_ORDERABLE_TYPES = ['int', 'string', 'bool', 'binary', 'date', 'timestamp']

@dataclass
class SortOp(UnaryDataFrameOp):
    SORT_DIRECTIONS = ['asc', 'desc']

    def __post_init__(self):
        self.sort_columns: List[ColumnRef] = []
        self.sort_directions: List[str] = []
        self.output_shape = None

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'SortOp':
        table = ctx.table_shape.get(self.father_df)

        # Only pick columns with orderable types to avoid AnalysisException on array/struct/map
        referencable_columns = ctx.get_all_referencable_columns(
            [self.father_df], required_types=_ORDERABLE_TYPES)
        if not referencable_columns:
            raise GenerationError(f"Table {self.father_df} has no referencable columns to sort by")

        # Select 1 to min(3, num_referencable) columns to sort by
        num_sort_cols = sample_int(1, min(3, len(referencable_columns)))

        # Generate ColumnRef selections (ColumnRef handles None names and ambiguous columns)
        for _ in range(num_sort_cols):
            col_ref = ColumnRef().decide_parameters(ctx=ctx, from_tables=[self.father_df], required_types=_ORDERABLE_TYPES, **kwargs)
            self.sort_columns.append(col_ref)
            self.sort_directions.append(sample_from(self.SORT_DIRECTIONS))

        self.output_shape = table.copy()
        return self

    def emit_code(self, **kwargs) -> str:
        sort_specs = []
        for col_ref, direction in zip(self.sort_columns, self.sort_directions):
            col_code = col_ref.emit_code(**kwargs)
            # Create proper sort expression
            if direction == 'asc':
                sort_specs.append(f"{col_code}.asc()")
            else:
                sort_specs.append(f"{col_code}.desc()")

        sort_spec_str = ", ".join(sort_specs)
        return f"{self.father_df}.sort({sort_spec_str})"

    def emit_code_flink(self, **kwargs) -> str:
        sort_specs = []
        for col_ref, direction in zip(self.sort_columns, self.sort_directions):
            col_code = col_ref.emit_code_flink(**kwargs)
            if direction == 'asc':
                sort_specs.append(f"({col_code}).asc")
            else:
                sort_specs.append(f"({col_code}).desc")
        sort_spec_str = ", ".join(sort_specs)
        return f"{self.father_df}.order_by({sort_spec_str})"

    @property
    def op_name(self) -> str:
        return "SortOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn
    from error.Error import GenerationError

    columns = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table = Table(columns=columns, qualifier="test_table")
    ctx = GenContext(table_shape={"df1": table})

    sort_op = SortOp(father_df="df1").decide_parameters(ctx=ctx)
    print("Emitted Code:", sort_op.emit_code())
    print("Sort Columns:", [col.chosen_column.name for col in sort_op.sort_columns])
    print("Sort Directions:", sort_op.sort_directions)
    print("Test OK")
