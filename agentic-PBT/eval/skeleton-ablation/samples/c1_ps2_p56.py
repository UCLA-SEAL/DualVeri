class StringAsciiClassMaskByMask(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda x: ''.join("
            "'U' if 'A' <= c <= 'Z' else "
            "'l' if 'a' <= c <= 'z' else "
            "'d' if '0' <= c <= '9' else "
            "'o' for c in x"
            ") if x is not None else None, "
            "StringType()"
            f")({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.mask(F.regexp_replace({col}, '[^A-Za-z0-9]', '_'), 'U', 'l', 'd', 'o')"