class IntTripleCsvNullFieldsByToCsvStruct(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = False
    output_type = "string"

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.to_csv(F.struct({col_a}, {col_b}, {col_c}))"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: "
            "('' if x is None else str(x)) + ',' + "
            "('' if y is None else str(y)) + ',' + "
            "('' if z is None else str(z)), "
            "StringType()"
            f")({col_a}, {col_b}, {col_c})"
        )