class StringHexTryToBinaryValidity(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: None if x is None else "
            "((len(x) % 2 == 0) and all(ch in '0123456789abcdefABCDEF' for ch in x)), "
            f"BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return (
            f"F.when({col}.isNull(), F.lit(None).cast('boolean'))"
            f".otherwise(F.try_to_binary({col}, 'hex').isNotNull())"
        )