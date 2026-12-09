class IntBitwiseNotTwosComplementIdentity(SimplePairedExpr):
    """Python arithmetic identity -x - 1 ≡ Spark bitwise_not(x) for signed ints."""
    col_types   = ["int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: -x - 1 if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.bitwise_not({col})"