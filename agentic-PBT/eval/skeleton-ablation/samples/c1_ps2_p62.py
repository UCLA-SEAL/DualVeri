class IntModularYmdMakeDate(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = False
    output_type = "date"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: None if x is None or y is None or z is None "
            "else __import__('datetime').date(2000 + (x % 50), 1 + (y % 12), 1 + (z % 28)), "
            "DateType()"
            f")({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.make_date("
            f"(F.lit(2000) + F.pmod({col_a}, F.lit(50))).cast('int'), "
            f"(F.lit(1) + F.pmod({col_b}, F.lit(12))).cast('int'), "
            f"(F.lit(1) + F.pmod({col_c}, F.lit(28))).cast('int')"
            ")"
        )