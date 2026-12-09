class StringLevenshteinEditDistance(SimplePairedExpr):
    col_types   = ["string", "string"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.levenshtein({col_a}, {col_b})"

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda a, b: None if a is None or b is None else "
            "__import__('functools').reduce("
            "lambda prev, ca: __import__('functools').reduce("
            "lambda row, jb: row + [min("
            "row[-1] + 1, "
            "prev[len(row)] + 1, "
            "prev[len(row) - 1] + (0 if ca == jb[1] else 1)"
            ")], "
            "enumerate(b, 1), "
            "[prev[0] + 1]"
            "), "
            "a, "
            "list(range(len(b) + 1))"
            ")[-1], "
            f"IntegerType())({col_a}, {col_b})"
        )