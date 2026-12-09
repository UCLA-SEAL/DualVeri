from generator.df.DataFrameOp import BinaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_from, sample_column_name
from dataclasses import dataclass, replace
from typing import Optional
from error.Error import GenerationError, UnsupportedVersionError

@dataclass
class ExceptOp(BinaryDataFrameOp):
    """Except operation (set difference) for two DataFrames."""
    EXCEPT_TYPES = ['exceptAll']

    @property
    def version(self) -> str: return "2.4"

    def __post_init__(self):
        self.except_type: str = None
        self.output_shape = None
        self.selected_col1 = None  # Column from first table (if active renaming)
        self.selected_col2 = None  # Column from second table (if active renaming)
        self.unified_col_name: Optional[str] = None  # Unified name for columns (if active renaming)

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'ExceptOp':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.except_type = sample_from(self.EXCEPT_TYPES)

        shape1 = ctx.table_shape.get(self.father1_df)
        shape2 = ctx.table_shape.get(self.father2_df)

        if not shape1 or not shape2:
            raise GenerationError(f"Tables {self.father1_df} or {self.father2_df} not found in context")

        # Try active renaming if enabled
        if ctx.allow_active_renaming:
            try:
                self.selected_col1, self.selected_col2 = ctx.get_same_type_referencable_column_from_two_tables(
                    self.father1_df, self.father2_df
                )
                # Generate unified column name
                self.unified_col_name = sample_column_name(min_length=4, max_length=8)

                # Create updated shapes with single unified column
                unified_col1 = replace(self.selected_col1, name=self.unified_col_name, qualifier=None)
                shape1 = shape1.copy()
                shape1.columns = [unified_col1]

                unified_col2 = replace(self.selected_col2, name=self.unified_col_name, qualifier=None)
                shape2 = shape2.copy()
                shape2.columns = [unified_col2]
            except GenerationError:
                # If active renaming fails, fall through to regular logic
                pass

        # Check shape compatibility
        if not shape1.is_compatible_shape(shape2):
            raise GenerationError(
                f"Except requires same shape: "
                f"{self.father1_df} has {len(shape1.columns)} cols, "
                f"{self.father2_df} has {len(shape2.columns)} cols, "
                f"and matching types"
            )

        # Use the schema from first dataframe
        self.output_shape = shape1.copy()
        return self

    def emit_code(self, **kwargs) -> str:
        if self.selected_col1 is not None and self.selected_col2 is not None:
            # Active renaming case: generate select with rename
            col1_ref = self.selected_col1.emit_reference_code()
            col2_ref = self.selected_col2.emit_reference_code()
            return f"{self.father1_df}.select(F.col('{col1_ref}').alias('{self.unified_col_name}')).{self.except_type}({self.father2_df}.select(F.col('{col2_ref}').alias('{self.unified_col_name}')))"
        else:
            # Regular case without renaming
            return f"{self.father1_df}.{self.except_type}({self.father2_df})"

    def emit_code_flink(self, **kwargs) -> str:
        # Flink: exceptAll → minus_all
        if self.selected_col1 is not None and self.selected_col2 is not None:
            col1_ref = self.selected_col1.emit_reference_code()
            col2_ref = self.selected_col2.emit_reference_code()
            return (f"{self.father1_df}.select(T.col('{col1_ref}').alias('{self.unified_col_name}'))"
                    f".minus_all({self.father2_df}.select(T.col('{col2_ref}').alias('{self.unified_col_name}')))")
        return f"{self.father1_df}.minus_all({self.father2_df})"

    @property
    def op_name(self) -> str:
        return "ExceptOp"


if __name__ == "__main__":
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn

    columns1 = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table1 = Table(columns=columns1, qualifier="table1")

    columns2 = [IntColumn(name="id", nullable=False), StringColumn(name="value", nullable=False)]
    table2 = Table(columns=columns2, qualifier="table2")

    ctx = GenContext(table_shape={"df1": table1, "df2": table2})

    except_op = ExceptOp(father1_df="df1", father2_df="df2").decide_parameters(ctx=ctx)
    print("Emitted Code:", except_op.emit_code())
    print("Except Type:", except_op.except_type)
    print("Output Shape:", [(col.name, type(col).__name__) for col in except_op.output_shape.columns])
    print("Test OK")
