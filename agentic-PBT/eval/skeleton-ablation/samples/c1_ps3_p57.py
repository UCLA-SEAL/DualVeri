class StddevSampPartitionDefinedImpliesGlobalNonNegative(AggProperty):
    min_version = "2.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.stddev_samp({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.stddev_samp({val}).alias('_s'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_s')))).alias('_n'))"
            f".collect()[0]._n"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"if {q_local} > 0:",
            f"    assert {q_global} is not None, "
            f"f'violated: local defined count={{repr({q_local})}} but global stddev_samp is None'",
            f"    _tol = 1e-6 + 1e-6 * abs(float({q_global}))",
            f"    assert float({q_global}) >= -_tol, "
            f"f'violated: global stddev_samp negative: {{repr({q_global})}}, local defined count={{repr({q_local})}}'",
        ]