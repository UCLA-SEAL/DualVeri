class ArrayAggSizeFlattenEqualsGlobalSize(AggProperty):
    min_version = "3.5"
    val_types = ["int"]
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.coalesce(F.array_size(F.array_agg({val})), F.lit(0)).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_a'))"
            f".agg(F.coalesce("
            f"F.array_size(F.flatten(F.collect_list(F.col('_a')))), "
            f"F.lit(0)"
            f").alias('_r'))"
            f".collect()[0]._r"
        )