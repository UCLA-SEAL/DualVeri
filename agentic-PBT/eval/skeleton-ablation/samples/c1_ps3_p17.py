class PercentileApproxZeroEqualsPartitionMin(AggProperty):
    min_version = "3.1"
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.percentile_approx({val}, 0.0).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.percentile_approx({val}, 0.0).alias('_p'))"
            f".agg(F.min(F.col('_p')).alias('_r'))"
            f".collect()[0]._r"
        )