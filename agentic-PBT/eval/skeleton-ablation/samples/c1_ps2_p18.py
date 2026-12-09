class DateDaysBetweenByDateSubtraction(SimplePairedExpr):
    """Python date subtraction (y - x).days  ≡  F.datediff(y, x)"""
    col_types   = ["date", "date"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.udf(lambda x, y: (y - x).days if x is not None and y is not None else None, "
            f"IntegerType())({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.datediff({col_b}, {col_a})"