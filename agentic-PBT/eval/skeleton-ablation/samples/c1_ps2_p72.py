class IntPmod360RightAngleByCosRadians(SimplePairedExpr):
    col_types = ["int"]
    is_bool = True

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ((x % 360) == 90 or (x % 360) == 270) "
            f"if x is not None else None, BooleanType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"(F.abs(F.cos(F.radians(F.pmod({col}, F.lit(360))))) < F.lit(1e-12))"