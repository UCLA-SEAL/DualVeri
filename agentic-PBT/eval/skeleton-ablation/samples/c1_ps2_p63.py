class IntSecondNonNull3ByArrayCompact(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = False
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.try_element_at("
            f"F.array_compact(F.array({col_a}, {col_b}, {col_c})), "
            f"F.lit(2)"
            f")"
        )

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.udf("
            f"lambda x, y, z: (lambda xs: xs[1] if len(xs) >= 2 else None)"
            f"([v for v in (x, y, z) if v is not None]), "
            f"IntegerType()"
            f")({col_a}, {col_b}, {col_c})"
        )