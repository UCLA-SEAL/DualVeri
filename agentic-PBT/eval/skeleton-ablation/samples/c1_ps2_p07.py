class StringAsciiDigitsOnlyRegexFullMatch(SimplePairedExpr):
    """Python ASCII digit-only predicate ≡ Spark Java-regex full-string match."""
    col_types   = ["string"]
    is_bool     = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: all('0' <= c <= '9' for c in x) "
            f"if x is not None else None, BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.rlike({col}, F.lit(r'\\A[0-9]*\\z'))"