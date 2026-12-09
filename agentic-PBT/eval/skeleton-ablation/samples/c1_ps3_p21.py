class RegrR2SelfDefinedPartitionImpliesGlobalR2One(AggProperty):
    min_version = "3.5.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_r2({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"({sink}.groupBy([{key}])"
            f".agg(F.regr_r2({val}, {val}).alias('_r'))"
            f".where(F.col('_r').isNotNull())"
            f".limit(1).count() > 0)"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert (not {q_local}) or ({q_global} is not None and abs({q_global} - 1.0) <= (1e-6 + 1e-6 * abs(1.0))), "
            f"f'violated: per-key regr_r2(val,val) is defined but global regr_r2(val,val)={{repr({q_global})}}'"
        ]