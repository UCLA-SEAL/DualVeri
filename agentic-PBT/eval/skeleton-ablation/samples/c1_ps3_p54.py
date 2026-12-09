class VarSampAnyPartitionDefinedImpliesGlobalNonNegative(AggProperty):
    min_version = "1.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.var_samp({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.var_samp({val}).alias('_v'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_v')))).alias('_n'))"
            f".collect()[0]._n"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"if {q_local} > 0:",
            f"    assert {q_global} is not None, "
            f"f'violated: local defined count={{repr({q_local})}} but global var_samp is None'",
            f"    assert {q_global} >= -1e-6, "
            f"f'violated: global var_samp negative: {{repr({q_global})}} with local defined count={{repr({q_local})}}'",
        ]