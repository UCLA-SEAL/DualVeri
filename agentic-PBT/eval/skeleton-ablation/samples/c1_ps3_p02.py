class CountIfGeqPartitionMax(AggProperty):
    min_version = "3.5.0"
    val_types = ['bool']
    relation = "geq"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.count_if({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.count_if({val}).alias('_c'))"
            f".agg(F.coalesce(F.max(F.col('_c')), F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )