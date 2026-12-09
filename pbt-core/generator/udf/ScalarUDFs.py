"""Concrete scalar UDF expressions.

All lambdas handle None explicitly: lambda x: <expr> if x is not None else None
Exception: UDFIsNull — None is a valid input (returns True).
"""

from dataclasses import replace
from generator.udf.UDFExpr import UDFExpr
from generator.shape import IntColumn, DoubleColumn, StringColumn, BoolColumn


class UDFAbsInt(UDFExpr):
    @property
    def required_input_types(self): return ['int']
    @property
    def udf_lambda(self): return "lambda x: abs(x) if x is not None else None"
    @property
    def return_type_code(self): return "IntegerType()"
    def _make_output_column(self): return IntColumn(name=None, nullable=True)


class UDFSquareInt(UDFExpr):
    @property
    def required_input_types(self): return ['int']
    @property
    def udf_lambda(self): return "lambda x: x * x if x is not None else None"
    @property
    def return_type_code(self): return "IntegerType()"
    def _make_output_column(self): return IntColumn(name=None, nullable=True)


class UDFNegateInt(UDFExpr):
    @property
    def required_input_types(self): return ['int']
    @property
    def udf_lambda(self): return "lambda x: -x if x is not None else None"
    @property
    def return_type_code(self): return "IntegerType()"
    def _make_output_column(self): return IntColumn(name=None, nullable=True)


class UDFNegateDouble(UDFExpr):
    @property
    def required_input_types(self): return ['double', 'float']
    @property
    def udf_lambda(self): return "lambda x: -x if x is not None else None"
    @property
    def return_type_code(self): return "DoubleType()"
    def _make_output_column(self): return DoubleColumn(name=None, nullable=True)


class UDFStrLen(UDFExpr):
    @property
    def required_input_types(self): return ['string']
    @property
    def udf_lambda(self): return "lambda x: len(x) if x is not None else None"
    @property
    def return_type_code(self): return "IntegerType()"
    def _make_output_column(self): return IntColumn(name=None, nullable=True)


class UDFStrUpper(UDFExpr):
    @property
    def required_input_types(self): return ['string']
    @property
    def udf_lambda(self): return "lambda x: x.upper() if x is not None else None"
    @property
    def return_type_code(self): return "StringType()"
    def _make_output_column(self): return StringColumn(name=None, nullable=True)


class UDFStrLower(UDFExpr):
    @property
    def required_input_types(self): return ['string']
    @property
    def udf_lambda(self): return "lambda x: x.lower() if x is not None else None"
    @property
    def return_type_code(self): return "StringType()"
    def _make_output_column(self): return StringColumn(name=None, nullable=True)


class UDFStrReverse(UDFExpr):
    @property
    def required_input_types(self): return ['string']
    @property
    def udf_lambda(self): return "lambda x: x[::-1] if x is not None else None"
    @property
    def return_type_code(self): return "StringType()"
    def _make_output_column(self): return StringColumn(name=None, nullable=True)


class UDFStrStrip(UDFExpr):
    @property
    def required_input_types(self): return ['string']
    @property
    def udf_lambda(self): return "lambda x: x.strip() if x is not None else None"
    @property
    def return_type_code(self): return "StringType()"
    def _make_output_column(self): return StringColumn(name=None, nullable=True)


class UDFIsEven(UDFExpr):
    @property
    def required_input_types(self): return ['int']
    @property
    def udf_lambda(self): return "lambda x: (x % 2 == 0) if x is not None else None"
    @property
    def return_type_code(self): return "BooleanType()"
    def _make_output_column(self): return BoolColumn(name=None, nullable=True)


class UDFIsPositive(UDFExpr):
    @property
    def required_input_types(self): return ['int', 'double']
    @property
    def udf_lambda(self): return "lambda x: (x > 0) if x is not None else None"
    @property
    def return_type_code(self): return "BooleanType()"
    def _make_output_column(self): return BoolColumn(name=None, nullable=True)


class UDFIsNull(UDFExpr):
    """Returns True when the value is None — None input is intentional here."""
    @property
    def required_input_types(self): return ['int', 'string', 'double']
    @property
    def udf_lambda(self): return "lambda x: x is None"
    @property
    def return_type_code(self): return "BooleanType()"
    def _make_output_column(self): return BoolColumn(name=None, nullable=False)
