class IntBoolStructJsonNullFields(SimplePairedExpr):
    col_types   = ["int", "bool"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col_i: str, col_flag: str) -> str:
        return (
            "F.udf("
            "lambda x, y: None if x is None or y is None "
            "else ('{\"i\":%d,\"flag\":%s}' % (x, 'true' if y else 'false')), "
            "StringType()"
            f")({col_i}, {col_flag})"
        )

    def emit_pyspark_str(self, col_i: str, col_flag: str) -> str:
        return (
            f"F.when(({col_i}).isNull() | ({col_flag}).isNull(), "
            f"F.lit(None).cast('string'))"
            f".otherwise(F.to_json(F.struct(({col_i}).alias('i'), "
            f"({col_flag}).alias('flag')), {{'ignoreNullFields': 'false'}}))"
        )