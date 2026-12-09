class StringEltOneBasedChoice3(SimplePairedExpr):
    col_types   = ["int", "string", "string", "string"]
    is_bool     = False
    output_type = "string"

    def emit_pyspark_str(self, x: str, y: str, z: str, w: str) -> str:
        return f"F.elt({x}, {y}, {z}, {w})"

    def emit_udf_str(self, x: str, y: str, z: str, w: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z, w: None if x is None or x < 1 or x > 3 "
            "else (y, z, w)[x - 1], "
            f"StringType())({x}, {y}, {z}, {w})"
        )