class DateTruncYearByReplace(SimplePairedExpr):
    """x.replace(month=1, day=1)  ≡  F.trunc(col, 'YEAR')"""
    col_types   = ["date"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.replace(month=1, day=1) if x is not None else None,"
            f" DateType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.trunc({col}, 'YEAR')"