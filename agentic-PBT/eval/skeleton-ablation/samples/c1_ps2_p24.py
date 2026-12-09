class StringLikeAnyCharGapAtoB(SimplePairedExpr):
    col_types = ["string"]
    is_bool = True

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.like({col}, F.lit('%a_b%'))"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: None if x is None else "
            "any((x[i] == 'a' and x[i+2] == 'b') for i in range(len(x) - 2)), "
            f"BooleanType())({col})"
        )