class StringFiniteMapLookupByElementAt(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: {{'ant': 1, 'bee': 2, 'cat': 3, 'dog': 4}}.get(x), "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return (
            "F.element_at("
            "F.create_map("
            "F.lit('ant'), F.lit(1), "
            "F.lit('bee'), F.lit(2), "
            "F.lit('cat'), F.lit(3), "
            "F.lit('dog'), F.lit(4)"
            f"), {col})"
        )