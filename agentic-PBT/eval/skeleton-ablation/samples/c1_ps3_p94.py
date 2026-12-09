class P94(AggProperty):
    min_version = "4.1.1"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.array_min(F.shuffle(F.array_agg({val}))).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_pa'))"
            f".agg(F.array_min(F.shuffle(F.flatten(F.collect_list(F.col('_pa'))))).alias('_r'))"
            f".collect()[0]._r"
        )