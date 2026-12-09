class ArrayAggShuffleSortedDistinctSizeFlattenEqualsGlobalShuffleSortedDistinctSize(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.coalesce("
            f"F.array_size(F.array_distinct(F.sort_array(F.shuffle(F.array_agg({val}))))), "
            f"F.lit(0)"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_partition_array_agg'))"
            f".agg("
            f"F.coalesce("
            f"F.array_size("
            f"F.array_distinct("
            f"F.sort_array("
            f"F.shuffle("
            f"F.flatten(F.collect_list(F.col('_partition_array_agg')))"
            f")"
            f")"
            f")"
            f"), "
            f"F.lit(0)"
            f").alias('_r')"
            f").collect()[0]._r"
        )