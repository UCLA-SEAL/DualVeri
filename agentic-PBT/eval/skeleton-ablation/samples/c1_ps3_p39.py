class VarPopNullIffNoPartitionVarPop(AggProperty):
    min_version = "1.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.var_pop({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.var_pop({val}).alias('_vp'))"
            f".agg(F.size(F.array_compact(F.collect_list(F.col('_vp')))).alias('_n'))"
            f".collect()[0]._n"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global var_pop nullness={{repr({q_global})}}, "
            f"non_null_partition_var_pop_count={{repr({q_local})}}'"
        ]