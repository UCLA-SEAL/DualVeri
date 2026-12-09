class DoubleLog1pDomainNaNBoundary(SimplePairedExpr):
    col_types   = ["double"]
    is_bool     = True
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: None if x is None else ((x != x) or (x < -1.0)),"
            f" BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.isnan(F.log1p({col}))"