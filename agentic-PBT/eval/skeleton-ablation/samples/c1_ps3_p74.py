class ArrayAggCompactDistinctMinFlattenEqualsGlobalCompactDistinctMin(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_min(F.array_distinct(F.array_compact(F.array_agg({val})))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('partition_array_agg'))"
            f".agg("
            f"F.array_min("
            f"F.array_distinct("
            f"F.array_compact("
            f"F.flatten(F.collect_list(F.col('partition_array_agg')))"
            f")"
            f")"
            f").alias('_r')"
            f").collect()[0]._r"
        )