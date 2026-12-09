class IntPmod100HypotDiskPredicate(SimplePairedExpr):
    col_types = ["int", "int"]
    is_bool = True

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf(lambda x, y: "
            "(((x % 100) ** 2 + (y % 100) ** 2) <= 10100) "
            "if x is not None and y is not None else None, "
            f"BooleanType())({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.hypot(F.pmod({col_a}, F.lit(100)), "
            f"F.pmod({col_b}, F.lit(100))) <= F.lit(100.5)"
        )