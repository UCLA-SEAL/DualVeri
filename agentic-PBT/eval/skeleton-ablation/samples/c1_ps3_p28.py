class VarSampDefinedIfAnyPartitionVarSampDefined(AggProperty):
    min_version = "2.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.var_samp({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.var_samp({val}).alias('_vs'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_vs')))).alias('_n'))"
            f".collect()[0]._n"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_local} <= 0) or ({q_global} is not None), "
            f"f'violated: local_defined_count={{{q_local}!r}}, global_var_samp={{{q_global}!r}}'"
        ]