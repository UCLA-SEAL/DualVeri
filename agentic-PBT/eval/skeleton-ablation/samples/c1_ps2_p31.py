class StringReplaceOverlappingAAByB(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: x.replace('aa', 'b') if x is not None else None, "
            f"StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.replace({col}, F.lit('aa'), F.lit('b'))"