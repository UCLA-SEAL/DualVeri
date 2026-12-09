class DateNextMondayByOrdinal(SimplePairedExpr):
    """date.fromordinal(date.toordinal() + next-Monday delta) ≡ F.next_day(date, 'Mon')"""
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.fromordinal(x.toordinal() + (((0 - x.weekday()) % 7) or 7)) "
            f"if x is not None else None, DateType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.next_day({col}, 'Mon')"