class P81(SimplePairedExpr):
    col_types = ["double"]
    is_bool = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda x: None if x is None else "
            "(False if (x != x or x == float('inf') or x == float('-inf')) else x == int(x)), "
            "BooleanType()"
            f")({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return (
            f"F.when({col}.isNull(), F.lit(None).cast('boolean'))"
            f".when(F.isnan({col}) | ({col} == F.lit(float('inf'))) | ({col} == F.lit(float('-inf'))), F.lit(False))"
            f".otherwise(F.rint({col}) == {col})"
        )