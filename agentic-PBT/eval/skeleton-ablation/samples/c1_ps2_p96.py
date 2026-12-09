class StringAsciiOnlyByBitLengthCharLength(SimplePairedExpr):
    col_types = ["string"]
    is_bool = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: all(ord(ch) < 128 for ch in x) if x is not None else None, "
            f"BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"(F.bit_length({col}) == (F.length({col}) * 8))"