class IntArrayExcept2Cardinality(SimplePairedExpr):
    col_types   = ["int", "int", "int", "int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, a: str, b: str, c: str, d: str) -> str:
        return (
            "F.udf("
            "lambda a, b, c, d: None if any(x is None for x in (a, b, c, d)) "
            "else len({v for v in (a, b) if v not in (c, d)}), "
            "IntegerType()"
            f")({a}, {b}, {c}, {d})"
        )

    def emit_pyspark_str(self, a: str, b: str, c: str, d: str) -> str:
        return (
            f"F.when(({a}).isNull() | ({b}).isNull() | ({c}).isNull() | ({d}).isNull(), "
            f"F.lit(None).cast('int')).otherwise("
            f"F.size(F.array_except(F.array({a}, {b}), F.array({c}, {d}))))"
        )