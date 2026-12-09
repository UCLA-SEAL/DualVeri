class P81(AggProperty):
    min_version = "4.1"
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.sort_array("
            f"F.array_distinct("
            f"F.array_compact(F.array_agg({val}))"
            f")"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_partition_array_agg'))"
            f".agg("
            f"F.sort_array("
            f"F.array_distinct("
            f"F.array_compact("
            f"F.flatten(F.collect_list(F.col('_partition_array_agg')))"
            f")"
            f")"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert {q_global} == {q_local}, "
            f"f'violated: global={{repr({q_global})}} local={{repr({q_local})}}'",
        ]