class RegrCountSelfZeroIffPartitionMaxZero(AggProperty):
    min_version = "4.1.1"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.coalesce(F.regr_count({val}, {val}), F.lit(0)).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_count({val}, {val}).alias('_c'))"
            f".agg(F.coalesce(F.array_max(F.collect_list(F.col('_c'))), F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} == 0) == ({q_local} == 0), "
            f"f'violated: global regr_count zero iff max per-key zero failed; "
            f"global={{repr({q_global})}}, local_max={{repr({q_local})}}'"
        ]