class DateLastDayOfMonthLeapTable(SimplePairedExpr):
    """Explicit Gregorian month-end calculation ≡ F.last_day(date_col)."""
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda x: x.replace(day=("
            "31 if x.month in (1, 3, 5, 7, 8, 10, 12) else "
            "30 if x.month in (4, 6, 9, 11) else "
            "29 if (x.year % 4 == 0 and (x.year % 100 != 0 or x.year % 400 == 0)) else "
            "28"
            ")) if x is not None else None, "
            "DateType()"
            f")({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.last_day({col})"