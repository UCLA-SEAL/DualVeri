class IntSignumByThreeWayComparison(SimplePairedExpr):
    """float((x > 0) - (x < 0)) ≡ F.signum(col) for integer inputs"""
    col_types   = ["int"]
    is_bool     = False
    output_type = "double"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: float((x > 0) - (x < 0)) if x is not None else None, "
            f"DoubleType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.signum({col})"