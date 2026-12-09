"""UDFExpr: base class for scalar UDF expressions.

UDFs are emitted as:
    F.udf(lambda x: <body> if x is not None else None, ReturnType())(F.col('colname'))

The lambda runs on Python scalars (not Column API), so None-handling is explicit.
All types are available via `from pyspark.sql.types import *` in emit_startup_code.
"""

from generator.expr.expr import Expr
from generator.expr.columnref import ColumnRef
from generator.program.GenContext import GenContext
from typing import List


class UDFExpr(Expr):
    """Abstract base for scalar UDF expressions."""

    @property
    def required_input_types(self) -> List[str]:
        raise NotImplementedError

    @property
    def udf_lambda(self) -> str:
        """Python lambda string, e.g. 'lambda x: abs(x) if x is not None else None'"""
        raise NotImplementedError

    @property
    def return_type_code(self) -> str:
        """PySpark type string, e.g. 'IntegerType()'"""
        raise NotImplementedError

    def decide_parameters(self, ctx: GenContext, from_tables, **kwargs) -> 'UDFExpr':
        self.ref_column = ColumnRef().decide_parameters(
            ctx=ctx, from_tables=from_tables,
            required_types=self.required_input_types, **kwargs)
        self.output_column = self._make_output_column()
        self.shape = self.output_column
        return self

    def _make_output_column(self):
        raise NotImplementedError

    def emit_code(self, **kwargs) -> str:
        col_code = self.ref_column.emit_code()
        return f"F.udf({self.udf_lambda}, {self.return_type_code})({col_code})"
