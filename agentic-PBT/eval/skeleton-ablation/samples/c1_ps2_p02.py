class StringTranslateAsciiVowelsDelete(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.translate({col}, 'aeiouy', '4310')"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: x.translate({97: 52, 101: 51, 105: 49, "
            "111: 48, 117: None, 121: None}) if x is not None else None, "
            f"StringType())({col})"
        )