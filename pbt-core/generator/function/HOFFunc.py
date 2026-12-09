"""Higher-Order Functions (HOF) for PySpark arrays.

Supports: transform, filter (array), exists, forall.
All require PySpark >= 3.1.

The lambda parameter `_x` is a PySpark Column expression (Column API, not Python
scalar), so body expressions use Column methods: `_x > F.lit(5)`, `_x.isNotNull()`.
"""

from generator.program.GenContext import GenContext
from generator.expr.expr import Expr
from generator.shape import ArrayColumn, BoolColumn
from generator.function.LambdaFunc import sample_lambda_func
from generator.util import sample_from
from error.Error import GenerationError, UnsupportedVersionError
from dataclasses import replace


def _get_array_cols(ctx: GenContext, from_tables):
    cols = ctx.get_all_referencable_columns(from_tables, required_types=['array'])
    return [c for c in cols
            if isinstance(c, ArrayColumn) and c.element_type is not None and c.name is not None]


class TransformFunc(Expr):
    """F.transform(array_col, lambda _x: scalar_body) → ArrayColumn (same element type).
    Version: 3.1+
    """

    @property
    def version(self) -> str:
        return "3.1"

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'TransformFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(
                self.__class__.__name__, self.version, ctx.pyspark_version)

        array_cols = _get_array_cols(ctx, from_tables)
        if not array_cols:
            raise GenerationError(f"No array columns in {from_tables} for TransformFunc")

        self._array_col = sample_from(array_cols)
        elem_type = self._array_col.element_type.type
        lf = sample_lambda_func('scalar', elem_type)
        self._body = lf.emit_body()
        self.shape = ArrayColumn(
            name=None,
            element_type=replace(self._array_col.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.transform(F.col('{self._array_col.name}'), lambda _x: {self._body})"


class FilterArrayFunc(Expr):
    """F.filter(array_col, lambda _x: bool_body) → ArrayColumn (same element type).
    Version: 3.1+
    """

    @property
    def version(self) -> str:
        return "3.1"

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'FilterArrayFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(
                self.__class__.__name__, self.version, ctx.pyspark_version)

        array_cols = _get_array_cols(ctx, from_tables)
        if not array_cols:
            raise GenerationError(f"No array columns in {from_tables} for FilterArrayFunc")

        self._array_col = sample_from(array_cols)
        elem_type = self._array_col.element_type.type
        lf = sample_lambda_func('bool', elem_type)
        self._body = lf.emit_body()
        self.shape = ArrayColumn(
            name=None,
            element_type=replace(self._array_col.element_type, name=None, qualifier=None),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.filter(F.col('{self._array_col.name}'), lambda _x: {self._body})"


class ExistsFunc(Expr):
    """F.exists(array_col, lambda _x: bool_body) → BoolColumn.
    Version: 3.1+
    """

    @property
    def version(self) -> str:
        return "3.1"

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'ExistsFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(
                self.__class__.__name__, self.version, ctx.pyspark_version)

        array_cols = _get_array_cols(ctx, from_tables)
        if not array_cols:
            raise GenerationError(f"No array columns in {from_tables} for ExistsFunc")

        self._array_col = sample_from(array_cols)
        elem_type = self._array_col.element_type.type
        lf = sample_lambda_func('bool', elem_type)
        self._body = lf.emit_body()
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.exists(F.col('{self._array_col.name}'), lambda _x: {self._body})"


class ForallFunc(Expr):
    """F.forall(array_col, lambda _x: bool_body) → BoolColumn.
    Version: 3.1+
    """

    @property
    def version(self) -> str:
        return "3.1"

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'ForallFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(
                self.__class__.__name__, self.version, ctx.pyspark_version)

        array_cols = _get_array_cols(ctx, from_tables)
        if not array_cols:
            raise GenerationError(f"No array columns in {from_tables} for ForallFunc")

        self._array_col = sample_from(array_cols)
        elem_type = self._array_col.element_type.type
        lf = sample_lambda_func('bool', elem_type)
        self._body = lf.emit_body()
        self.shape = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.forall(F.col('{self._array_col.name}'), lambda _x: {self._body})"


if __name__ == "__main__":
    import random
    from generator.program.GenContext import GenContext
    from generator.shape import Table, IntColumn, StringColumn, ArrayColumn

    random.seed(42)
    arr_int = ArrayColumn(name="arr_i", element_type=IntColumn(name=None, nullable=False))
    arr_str = ArrayColumn(name="arr_s", element_type=StringColumn(name=None, nullable=False))
    ctx = GenContext(
        table_shape={"df1": Table(columns=[arr_int, arr_str])},
        pyspark_version="3.5",
    )

    for cls in [TransformFunc, FilterArrayFunc, ExistsFunc, ForallFunc]:
        expr = cls()
        expr.decide_parameters(ctx=ctx, from_tables=["df1"])
        print(f"{cls.__name__}: {expr.emit_code()}")
        print(f"  shape: {type(expr.shape).__name__}")

    print("HOFFunc OK")
