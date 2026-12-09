class StringUtf8Crc32Checksum(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = "int"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.crc32(F.encode({col}, 'UTF-8'))"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda s: None if s is None else "
            "(__import__('functools').reduce("
            "lambda crc, b: "
            "__import__('functools').reduce("
            "lambda c, _: (c >> 1) ^ 0xEDB88320 if (c & 1) else (c >> 1), "
            "range(8), "
            "(crc ^ b) & 0xffffffff"
            ") & 0xffffffff, "
            "s.encode('UTF-8'), "
            "0xffffffff"
            ") ^ 0xffffffff) & 0xffffffff, "
            "LongType()"
            f")({col})"
        )