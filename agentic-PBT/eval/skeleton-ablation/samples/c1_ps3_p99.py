class ArrayAggShuffleDistinctMaxFlattenEqualsGlobalShuffleDistinctMax(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_max(F.array_distinct(F.shuffle(F.array_agg({val})))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_partition_array_agg'))"
            f".agg("
            f"F.array_max("
            f"F.array_distinct("
            f"F.shuffle("
            f"F.flatten(F.collect_list(F.col('_partition_array_agg')))"
            f")"
            f")"
            f").alias('_r')"
            f").collect()[0]._r"
        )