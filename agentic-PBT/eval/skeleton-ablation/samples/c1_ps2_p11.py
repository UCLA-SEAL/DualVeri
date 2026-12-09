class DoubleIsNaNBySelfInequality(SimplePairedExpr):
    col_types = ["double"]
    is_bool = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return f"F.udf(lambda x: (x != x) if x is not None else None, BooleanType())({col})"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.when({col}.isNull(), F.lit(None).cast('boolean')).otherwise(F.isnan({col}))"