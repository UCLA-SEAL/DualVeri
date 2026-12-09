class StringArrayJoinPipeNullReplacement(SimplePairedExpr):
    col_types = ["string", "string", "string"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf(lambda x, y, z: '|'.join(["
            "x if x is not None else '<NULL>', "
            "y if y is not None else '<NULL>', "
            "z if z is not None else '<NULL>'"
            "]), StringType())"
            f"({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.array_join(F.array({col_a}, {col_b}, {col_c}), '|', '<NULL>')"