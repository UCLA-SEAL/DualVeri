class StringSanitizedAsciiInitCap(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: ''.join(ch if (ch == ' ' or ch.isalpha()) else ' ' "
            "for ch in x).title() if x is not None else None, StringType())"
            f"({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.initcap(F.regexp_replace({col}, '[^A-Za-z ]', ' '))"