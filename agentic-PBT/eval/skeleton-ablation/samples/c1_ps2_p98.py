class IntNullValueCount3ByMapFilter(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: None if x is None else int(y is None) + int(z is None), "
            "IntegerType()"
            f")({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.size(F.map_filter("
            f"F.create_map(F.lit('a'), {col_a}, F.lit('b'), {col_b}, F.lit('c'), {col_c}), "
            "lambda k, v: v.isNull()"
            "))"
        )