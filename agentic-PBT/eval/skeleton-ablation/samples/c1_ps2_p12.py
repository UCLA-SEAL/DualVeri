class IntWidthBucket0To100ByTens(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: None if x is None else "
            f"(0 if x < 0 else (11 if x >= 100 else (x // 10) + 1)), "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.width_bucket({col}, F.lit(0), F.lit(100), F.lit(10))"