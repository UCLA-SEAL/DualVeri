class ArrayAggCompactDistinctMaxFlattenEqualsGlobalCompactDistinctMax(AggProperty):
    min_version = "3.5.0"
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_max("
            f"F.array_distinct("
            f"F.array_compact("
            f"F.array_agg({val})"
            f")"
            f")"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_partition_array_agg'))"
            f".agg("
            f"F.array_max("
            f"F.array_distinct("
            f"F.array_compact("
            f"F.flatten(F.collect_list(F.col('_partition_array_agg')))"
            f")"
            f")"
            f").alias('_r')"
            f")"
            f".collect()[0]._r"
        )