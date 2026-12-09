class P15(AggProperty):
    min_version = "2.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        nn_val = (
            f"F.when({val}.isNull(), F.lit(None).cast('long'))"
            f".otherwise(F.greatest({val}.cast('long'), F.lit(0)))"
        )
        return f"{sink}.agg(F.sum_distinct({nn_val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        nn_val = (
            f"F.when({val}.isNull(), F.lit(None).cast('long'))"
            f".otherwise(F.greatest({val}.cast('long'), F.lit(0)))"
        )
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.sum_distinct({nn_val}).alias('_s'))"
            f".agg(F.max(F.col('_s')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert (({q_global} is None and {q_local} is None) or "
            f"({q_global} is not None and {q_local} is not None and {q_global} >= {q_local})), "
            f"f'violated: global={{repr({q_global})}}, local_max={{repr({q_local})}}'"
        ]