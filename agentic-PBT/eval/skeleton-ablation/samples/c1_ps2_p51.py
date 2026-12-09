class StringCollapseAsciiSpaceRunsByRegexpReplace(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.regexp_replace({col}, ' +', ' ')"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda x: None if x is None else ''.join("
            "ch for i, ch in enumerate(x) "
            "if ch != ' ' or i == 0 or x[i - 1] != ' '"
            "), "
            "StringType()"
            f")({col})"
        )