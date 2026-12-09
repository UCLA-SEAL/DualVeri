class CovarSampSelfAnyPartitionDefinedImpliesGlobalNonNegative(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.covar_samp({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.covar_samp({val}, {val}).alias('_c'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_c')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"if {q_local} is not None and {q_local} > 0:",
            f"    assert {q_global} is not None, "
            f"f'violated: local has defined partition covar_samp count={{repr({q_local})}} but global is None'",
            f"    assert {q_global} >= -1e-6, "
            f"f'violated: global covar_samp self is negative: global={{repr({q_global})}}, local_defined_count={{repr({q_local})}}'",
        ]