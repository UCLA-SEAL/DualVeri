class DateMonthStartMonthsBetween(SimplePairedExpr):
    """Linear month-index difference between two dates ≡ months_between on canonical month starts."""
    col_types   = ["date", "date"]
    is_bool     = False
    output_type = "double"

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda x, y: float((y.year - x.year) * 12 + (y.month - x.month)) "
            "if x is not None and y is not None else None, "
            "DoubleType()"
            f")({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.months_between("
            f"F.make_date(F.year({col_b}), F.month({col_b}), F.lit(1)), "
            f"F.make_date(F.year({col_a}), F.month({col_a}), F.lit(1)), "
            "False)"
        )