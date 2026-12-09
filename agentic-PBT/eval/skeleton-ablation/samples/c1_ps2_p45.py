class IntMedian3ByArraySortComparisonNetwork(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = False
    output_type = "int"

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.when({col_a}.isNull() | {col_b}.isNull() | {col_c}.isNull(), "
            f"F.lit(None).cast('int'))"
            f".otherwise(F.array_sort(F.array({col_a}, {col_b}, {col_c}))[1])"
        )

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda a, b, c: None if a is None or b is None or c is None else "
            "(a if ((b <= a <= c) or (c <= a <= b)) else "
            "(b if ((a <= b <= c) or (c <= b <= a)) else c)), "
            "IntegerType()"
            f")({col_a}, {col_b}, {col_c})"
        )