class ModeBooleanDeterministicBoundedByPartitionModes(AggProperty):
    min_version = "4.1.1"
    val_types = ["bool"]
    relation = "bounded"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.select({val}.alias('_v'))"
            f".agg(F.expr('mode(_v, true)').alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.select({key}.alias('_k'), {val}.alias('_v'))"
            f".groupBy(F.col('_k'))"
            f".agg(F.expr('mode(_v, true)').alias('_m'))"
            f".agg("
            f"F.array_min(F.array_compact(F.collect_list(F.col('_m')))).alias('_l'), "
            f"F.array_max(F.array_compact(F.collect_list(F.col('_m')))).alias('_r')"
            f")"
            f".collect()[0])"
        )