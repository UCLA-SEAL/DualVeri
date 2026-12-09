class DateIso8601StringByDateFormat(SimplePairedExpr):
    """date.isoformat()  ≡  F.date_format(col, 'yyyy-MM-dd')"""
    col_types   = ["date"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.isoformat() if x is not None else None,"
            f" StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.date_format({col}, 'yyyy-MM-dd')"