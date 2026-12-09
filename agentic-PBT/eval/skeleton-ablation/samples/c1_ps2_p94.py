class DateWeekStartMondayByWeekdayDateSub(SimplePairedExpr):
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.fromordinal(x.toordinal() - x.weekday()) "
            f"if x is not None else None, DateType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.date_sub({col}, F.weekday({col}))"