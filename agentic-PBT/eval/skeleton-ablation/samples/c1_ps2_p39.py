class IntNullSelectStringByNvl2(SimplePairedExpr):
    col_types   = ["int", "string", "string"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.udf(lambda x, y, z: z if x is None else y, "
            f"StringType())({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.nvl2({col_a}, {col_b}, {col_c})"