class DateDayOfYearByTimetuple(SimplePairedExpr):
    """x.timetuple().tm_yday  ≡  F.dayofyear(col)"""
    col_types   = ["date"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.dayofyear({col})"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.timetuple().tm_yday if x is not None else None, "
            f"IntegerType())({col})"
        )