class IntPmodMillionIntegerSqrtBySqrtFloor(SimplePairedExpr):
    col_types = ["int"]
    is_bool = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: int((x % 1000000) ** 0.5) if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.floor(F.sqrt(F.pmod({col}, F.lit(1000000)))).cast('int')"