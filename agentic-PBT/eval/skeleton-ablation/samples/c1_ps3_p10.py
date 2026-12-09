class RegrAvgyBoundedByPartitionRegrAvgy(AggProperty):
    min_version = "3.5.0"
    val_types = ['int', 'float', 'double']
    val2_types = ['int', 'float', 'double']
    relation = "bounded"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_avgy({val}, {val2}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.regr_avgy({val}, {val2}).alias('_m'))"
            f".agg(F.min(F.col('_m')).alias('_l'), F.max(F.col('_m')).alias('_r'))"
            f".collect()[0])"
        )