class ProductPositivePartitionProductsImpliesGlobalPositive(AggProperty):
    min_version = "3.2"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.product({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"[r._p for r in {sink}.groupBy([{key}])"
            f".agg(F.product({val}).alias('_p'))"
            f".collect()]"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_parts = [p for p in {q_local} if p is not None]",
            f"if _parts and all(p > 0 for p in _parts):",
            f"    assert {q_global} is not None and {q_global} > 0, "
            f"f'violated: global product {{repr({q_global})}} is not positive "
            f"despite positive non-null per-key products {{repr({q_local})}}'",
        ]