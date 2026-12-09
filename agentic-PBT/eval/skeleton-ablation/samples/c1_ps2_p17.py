class DateQuarterByMonthArithmetic(SimplePairedExpr):
    """((x.month - 1) // 3) + 1  ≡  F.quarter(col)"""
    col_types   = ["date"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ((x.month - 1) // 3) + 1 if x is not None else None,"
            f" IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.quarter({col})"