from generator.df.DataFrameOp import BinaryDataFrameOp
from generator.program.GenContext import GenContext
from generator.util import sample_column_name
from dataclasses import dataclass, replace
from typing import Optional
from error.Error import GenerationError, UnsupportedVersionError


@dataclass
class _IntersectBase(BinaryDataFrameOp):
    """Shared logic for intersect-family operations."""

    def __post_init__(self):
        self.output_shape = None
        self.selected_col1 = None
        self.selected_col2 = None
        self.unified_col_name: Optional[str] = None

    def _decide_shape(self, ctx: GenContext) -> None:
        shape1 = ctx.table_shape.get(self.father1_df)
        shape2 = ctx.table_shape.get(self.father2_df)

        if not shape1 or not shape2:
            raise GenerationError(f"Tables {self.father1_df} or {self.father2_df} not found in context")

        if ctx.allow_active_renaming:
            try:
                self.selected_col1, self.selected_col2 = ctx.get_same_type_referencable_column_from_two_tables(
                    self.father1_df, self.father2_df
                )
                self.unified_col_name = sample_column_name(min_length=4, max_length=8)
                unified_col1 = replace(self.selected_col1, name=self.unified_col_name, qualifier=None)
                shape1 = shape1.copy()
                shape1.columns = [unified_col1]
                unified_col2 = replace(self.selected_col2, name=self.unified_col_name, qualifier=None)
                shape2 = shape2.copy()
                shape2.columns = [unified_col2]
            except GenerationError:
                pass

        if not shape1.is_compatible_shape(shape2):
            raise GenerationError(
                f"Intersect requires same shape: "
                f"{self.father1_df} has {len(shape1.columns)} cols, "
                f"{self.father2_df} has {len(shape2.columns)} cols, "
                f"and matching types"
            )
        self.output_shape = shape1.copy()

    @property
    def _op_method(self) -> str:
        raise NotImplementedError

    def emit_code(self, **kwargs) -> str:
        if self.selected_col1 is not None and self.selected_col2 is not None:
            col1_ref = self.selected_col1.emit_reference_code()
            col2_ref = self.selected_col2.emit_reference_code()
            return (
                f"{self.father1_df}.select(F.col('{col1_ref}').alias('{self.unified_col_name}'))"
                f".{self._op_method}("
                f"{self.father2_df}.select(F.col('{col2_ref}').alias('{self.unified_col_name}')))"
            )
        return f"{self.father1_df}.{self._op_method}({self.father2_df})"

    @property
    def _flink_op_method(self) -> str:
        raise NotImplementedError

    def emit_code_flink(self, **kwargs) -> str:
        if self.selected_col1 is not None and self.selected_col2 is not None:
            col1_ref = self.selected_col1.emit_reference_code()
            col2_ref = self.selected_col2.emit_reference_code()
            return (
                f"{self.father1_df}.select(T.col('{col1_ref}').alias('{self.unified_col_name}'))"
                f".{self._flink_op_method}("
                f"{self.father2_df}.select(T.col('{col2_ref}').alias('{self.unified_col_name}')))"
            )
        return f"{self.father1_df}.{self._flink_op_method}({self.father2_df})"


@dataclass
class IntersectOp(_IntersectBase):
    """Intersect two DataFrames (distinct common rows). Available since PySpark 1.3."""

    @property
    def _op_method(self) -> str: return "intersect"

    @property
    def _flink_op_method(self) -> str: return "intersect"

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'IntersectOp':
        self._decide_shape(ctx)
        return self

    @property
    def op_name(self) -> str: return "IntersectOp"


@dataclass
class IntersectAllOp(_IntersectBase):
    """IntersectAll two DataFrames (all common rows, with duplicates). Requires PySpark >= 2.4."""

    @property
    def version(self) -> str: return "2.4"

    @property
    def _op_method(self) -> str: return "intersectAll"

    @property
    def _flink_op_method(self) -> str: return "intersect_all"

    def decide_parameters(self, ctx: GenContext, **kwargs) -> 'IntersectAllOp':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self._decide_shape(ctx)
        return self

    @property
    def op_name(self) -> str: return "IntersectAllOp"
