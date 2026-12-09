class DateAddSeventeenDaysByOrdinalBounded(SimplePairedExpr):
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return (
            f"F.when({col}.isNull(), F.lit(None).cast('date'))"
            f".when({col} <= F.lit('9999-12-14').cast('date'), F.date_add({col}, 17))"
            f".otherwise(F.lit(None).cast('date'))"
        )

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.fromordinal(x.toordinal() + 17) "
            f"if x is not None and x.toordinal() <= 3652042 else None, "
            f"DateType())({col})"
        )