class DoubleOutsideUnitIntervalByAcosNaN(SimplePairedExpr):
    col_types = ["double"]
    is_bool = True

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ((x != x) or x < -1.0 or x > 1.0) "
            f"if x is not None else None, BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return (
            f"F.when({col}.isNull(), F.lit(None).cast('boolean'))"
            f".otherwise(F.isnan(F.acos({col})))"
        )