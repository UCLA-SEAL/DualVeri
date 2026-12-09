class P37(AggProperty):
    min_version = "1.6"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"({sink}.agg(F.covar_pop({val}, {val}).alias('_r')).collect()[0]._r is not None)"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.covar_pop({val}, {val}).alias('_c'))"
            f".agg((F.array_size(F.array_compact(F.collect_list(F.col('_c')))) > F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )