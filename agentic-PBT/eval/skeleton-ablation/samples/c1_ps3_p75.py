class ArrayAggSortedMinFlattenEqualsGlobalSortedMin(AggProperty):
    min_version = "4.1.1"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_min(F.sort_array(F.array_agg({val}))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_a'))"
            f".agg(F.array_min(F.sort_array(F.flatten(F.collect_list(F.col('_a'))))).alias('_r'))"
            f".collect()[0]._r"
        )"