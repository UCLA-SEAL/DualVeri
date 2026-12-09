class DateUnixEpochDayByOrdinal(SimplePairedExpr):
    """x.toordinal() - 719163  ≡  F.unix_date(col)"""
    col_types   = ["date"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.toordinal() - 719163 if x is not None else None,"
            f" IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.unix_date({col})"