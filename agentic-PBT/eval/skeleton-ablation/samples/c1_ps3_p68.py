class ArrayAggMinFlattenEqualsGlobalMin(AggProperty):
    min_version = "3.3"
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.array_min(F.array_agg({val})).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_a'))"
            f".agg(F.array_min(F.flatten(F.collect_list(F.col('_a')))).alias('_r'))"
            f".collect()[0]._r"
        )