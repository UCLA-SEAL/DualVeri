class StringSecondPipeFieldBySplitPart(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.split('|')[1] if x is not None and '|' in x "
            f"else (None if x is None else ''), StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.split_part({col}, F.lit('|'), F.lit(2))"