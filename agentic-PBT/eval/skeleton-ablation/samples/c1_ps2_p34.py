class IntPmodMillionFloorLog2ByBitLength(SimplePairedExpr):
    col_types = ["int"]
    is_bool = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ((x % 1000000) + 1).bit_length() - 1 "
            f"if x is not None else None, IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.floor(F.log2(F.pmod({col}, F.lit(1000000)) + F.lit(1))).cast('int')"