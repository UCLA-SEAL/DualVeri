class ModeDeterministicUniformPartitionModesEqualsGlobal(AggProperty):
    min_version = "4.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.select(({val}).alias('_v'))"
            f".agg(F.expr('mode(_v, true)').alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.select(({key}).alias('_k'), ({val}).alias('_v'))"
            f".groupBy(F.col('_k'))"
            f".agg(F.expr('mode(_v, true)').alias('_pm'))"
            f".agg(F.array_distinct(F.array_compact(F.collect_list(F.col('_pm')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_modes = {q_local} or []",
            f"assert len(_modes) != 1 or {q_global} == _modes[0], "
            f"f'violated: global deterministic mode {{repr({q_global})}} != "
            f"unanimous non-null per-key deterministic mode {{repr(_modes[0])}}; "
            f"distinct non-null per-key modes={{repr(_modes)}}'",
        ]