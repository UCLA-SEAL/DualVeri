class P90(AggProperty):
    min_version = "3.5.0"
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.coalesce("
            f"F.array_size(F.shuffle(F.array_compact(F.array_agg({val})))), "
            f"F.lit(0)"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.coalesce(F.array_agg({val}), F.array().cast('array<int>')).alias('_pa'))"
            f".agg("
            f"F.coalesce("
            f"F.array_size(F.shuffle(F.array_compact(F.flatten(F.collect_list(F.col('_pa')))))), "
            f"F.lit(0)"
            f").alias('_r')"
            f").collect()[0]._r"
        )