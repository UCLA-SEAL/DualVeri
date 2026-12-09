class StringFirstAsciiDigitRunByRegexpExtract(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.regexp_extract({col}, r'[0-9]+', 0)"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda s: None if s is None else "
            "next((s[i:next((k for k in range(i, len(s)) "
            "if not ('0' <= s[k] <= '9')), len(s))] "
            "for i in range(len(s)) if '0' <= s[i] <= '9'), ''), "
            f"StringType())({col})"
        )