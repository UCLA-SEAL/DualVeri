class ArrayAggDistinctSortedFlattenEqualsGlobalDistinctSorted(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.coalesce("
            f"F.sort_array(F.array_distinct(F.array_agg({val}))), "
            f"F.array().cast('array<int>')"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.array_agg({val}).alias('_pa'))"
            f".agg("
            f"F.coalesce("
            f"F.sort_array(F.array_distinct(F.flatten(F.collect_list(F.col('_pa'))))), "
            f"F.array().cast('array<int>')"
            f").alias('_r')"
            f").collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert {q_global} == {q_local}, "
            f"f'violated: global={{repr({q_global})}} local={{repr({q_local})}}'",
        ]