class P26(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_intercept({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"[row._r for row in {sink}.groupBy([{key}])"
            f".agg(F.regr_intercept({val}, {val}).alias('_r'))"
            f".collect()]"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_parts = {q_local}",
            "_defined = [x for x in _parts if x is not None]",
            (
                f"assert (not _defined) or "
                f"({q_global} is not None and "
                f"all(abs(_x - {q_global}) <= 1e-6 + 1e-6 * abs({q_global}) "
                f"for _x in _defined)), "
                f"'violated: global=%r, per_key_defined=%r, all_per_key=%r' % "
                f"({q_global}, _defined, _parts)"
            ),
        ]