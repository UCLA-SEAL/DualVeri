class IntPmod100000BankersRoundTens(SimplePairedExpr):
    col_types = ["int"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: round(x % 100000, -1) if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.bround(F.pmod({col}, F.lit(100000)), -1)"