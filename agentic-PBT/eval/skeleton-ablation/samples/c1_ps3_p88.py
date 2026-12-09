class ArrayAggSortedDistinctMinFlattenEqualsGlobalSortedDistinctMin(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_min(F.array_distinct(F.sort_array(F.array_agg({val})))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_pa'))"
            f".agg("
            f"F.array_min("
            f"F.array_distinct("
            f"F.sort_array("
            f"F.flatten(F.collect_list(F.col('_pa')))"
            f")"
            f")"
            f").alias('_r')"
            f")"
            f".collect()[0]._r"
        )