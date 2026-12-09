class DateMonthNameEnglishByMonthTable(SimplePairedExpr):
    col_types   = ["date"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: "
            "('Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec')[x.month - 1] "
            "if x is not None else None, StringType())"
            f"({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.monthname({col})"