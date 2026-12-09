class IntPmod5SequenceCsvByRange(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.array_join(F.sequence(F.lit(1), F.pmod({col}, F.lit(5)) + F.lit(1)), ',')"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ','.join(str(i) for i in range(1, (x % 5) + 2)) "
            f"if x is not None else None, StringType())({col})"
        )