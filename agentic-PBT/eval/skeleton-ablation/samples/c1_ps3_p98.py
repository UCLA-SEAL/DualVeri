class ArrayAggCompactSortedDistinctMaxFlattenEqualsGlobalCompactSortedDistinctMax(AggProperty):
    min_version = "3.5"
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_max("
            f"F.array_distinct("
            f"F.sort_array("
            f"F.array_compact(F.array_agg({val}))"
            f"))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_partition_array_agg'))"
            f".agg("
            f"F.array_max("
            f"F.array_distinct("
            f"F.sort_array("
            f"F.array_compact("
            f"F.flatten(F.collect_list(F.col('_partition_array_agg')))"
            f")))).alias('_r')"
            f").collect()[0]._r"
        )