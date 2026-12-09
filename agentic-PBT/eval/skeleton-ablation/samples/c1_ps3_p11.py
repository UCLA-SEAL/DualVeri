class MinBySelfEqualsPartitionMinBySelf(AggProperty):
    min_version = "3.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.min_by({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.min_by({val}, {val}).alias('_m'))"
            f".agg(F.array_min(F.collect_list(F.col('_m'))).alias('_r'))"
            f".collect()[0]._r"
        )