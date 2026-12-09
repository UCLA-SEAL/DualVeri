class BoolSqlAndKleeneTruthTable(SimplePairedExpr):
    col_types = ["bool", "bool"]
    is_bool = True

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda a, b: False if (a is False or b is False) "
            "else None if (a is None or b is None) "
            "else True, "
            f"BooleanType())({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.when(({col_a} == F.lit(False)) | ({col_b} == F.lit(False)), F.lit(False))"
            f".when({col_a}.isNull() | {col_b}.isNull(), F.lit(None).cast('boolean'))"
            f".otherwise(F.lit(True))"
        )