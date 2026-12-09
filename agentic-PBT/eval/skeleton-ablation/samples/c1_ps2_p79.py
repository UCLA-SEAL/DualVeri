class DateAddTwelveMonthsLeapDayClamp(SimplePairedExpr):
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.add_months({col}, 12)"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: "
            "(x.replace(year=x.year + 1, day=28) "
            "if x.month == 2 and x.day == 29 "
            "else x.replace(year=x.year + 1)) "
            "if x is not None else None, DateType())"
            f"({col})"
        )