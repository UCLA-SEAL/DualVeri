class DateDayOfWeekIsoRemap(PairedExpr):
    """(isoweekday() % 7) + 1  ≡  F.dayofweek(col)"""
    is_bool = False

    def decide_parameters(self, ctx=None, from_tables=None, **kwargs):
        self._col = ColumnRef().decide_parameters(
            ctx=ctx, from_tables=from_tables, required_types=["date"]
        ).emit_code()
        from generator.shape import IntColumn
        self.shape = IntColumn(name=None, nullable=True)
        return self

    def emit_python_udf(self, **kwargs):
        udf_body = "lambda x: (x.isoweekday() % 7) + 1 if x is not None else None"
        return f"F.udf({udf_body}, IntegerType())({self._col})"

    def emit_pyspark_expr(self, **kwargs):
        return f"F.dayofweek({self._col})"