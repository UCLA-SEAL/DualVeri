class IntCeilDivBySeven(SimplePairedExpr):
    col_types = ["int"]
    is_bool = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: -((-x) // 7) if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.ceil({col} / F.lit(7)).cast('int')"