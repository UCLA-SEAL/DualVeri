class StringSha256Utf8HexBySha2(SimplePairedExpr):
    col_types = ["string"]

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.sha2(F.encode({col}, 'UTF-8'), 256)"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: __import__('hashlib').sha256("
            "x.encode('utf-8')).hexdigest() if x is not None else None, "
            f"'string')({col})"
        )