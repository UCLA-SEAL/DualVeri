class CovarSampSelfDefinedIfAnyPartitionCovarSampDefined(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.covar_samp({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.covar_samp({val}, {val}).alias('_c'))"
            f".agg(F.array_compact(F.collect_list(F.col('_c'))).alias('_parts'))"
            f".collect()[0]._parts"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_defined_parts = {q_local} or []",
            f"assert not _defined_parts or {q_global} is not None, "
            f"f'violated: per-key covar_samp(val, val) defined but global covar_samp(val, val) is null; "
            f"local={{repr(_defined_parts)}}, global={{repr({q_global})}}'",
        ]