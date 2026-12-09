class IntPmod256SingleByteByToBinaryHex(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "binary"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: bytes([x % 256]) if x is not None else None, "
            f"BinaryType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return (
            f"F.to_binary("
            f"F.lpad(F.hex(F.pmod({col}, F.lit(256))), 2, '0'), "
            f"F.lit('hex'))"
        )