class WithColumnRenamedRowsEqual(OperatorSpec):
    op_name = "withColumnRenamed"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) if ctx is not None else None
        if rng is None and ctx is not None:
            rng = getattr(ctx, "random", None)

        try:
            if hasattr(rng, "randrange"):
                n = int(rng.randrange(10**9))
            elif hasattr(rng, "integers"):
                n = int(rng.integers(0, 10**9))
            else:
                n = 0
        except Exception:
            n = 0

        self._offset = n
        self._new_base = f"__p05_withColumnRenamed_new_{n}__"
        self._missing_base = f"__p05_withColumnRenamed_missing_{n}__"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        offset = getattr(self, "_offset", 0)
        new_base = getattr(self, "_new_base", "__p05_withColumnRenamed_new__")
        missing_base = getattr(self, "_missing_base", "__p05_withColumnRenamed_missing__")

        return [
            "def _run_q():",
            *indented,
            f"    return {sink}",
            "",
            "_qdf = _run_q()",
            "_cols = list(_qdf.columns)",
            f"_offset = {offset}",
            "",
            "# Pick an existing column whose name is unique under Spark's usual",
            "# case-insensitive resolver.  If none exists, use a guaranteed-missing",
            "# name, in which case withColumnRenamed is specified to be a no-op.",
            "_old = None",
            "if _cols:",
            "    for _j in range(len(_cols)):",
            "        _cand = _cols[(_offset + _j) % len(_cols)]",
            "        if sum(1 for _d in _cols if _d.lower() == _cand.lower()) == 1:",
            "            _old = _cand",
            "            break",
            "if _old is None:",
            f"    _old = {missing_base!r}",
            "    _k = 0",
            "    while any(_d.lower() == _old.lower() for _d in _cols):",
            "        _k += 1",
            f"        _old = {missing_base!r} + str(_k)",
            "",
            "# Pick a fresh target name so the operation is a pure relabeling, not an",
            "# intentional creation of duplicate output labels.",
            f"_new = {new_base!r}",
            "_i = 0",
            "while any(_d.lower() == _new.lower() for _d in _cols):",
            "    _i += 1",
            f"    _new = {new_base!r} + str(_i)",
            "",
            "_expected_cols = [(_new if _c == _old else _c) for _c in _cols]",
            "if _old not in _cols:",
            "    _expected_cols = list(_cols)",
            "",
            "from pbt.util import compare_collected",
            "",
            "_qdf.cache()",
            "try:",
            "    _q_rows = _qdf.collect()",
            "    _rdf = _qdf.withColumnRenamed(_old, _new)",
            "    _r_rows = _rdf.collect()",
            "finally:",
            "    _qdf.unpersist()",
            "",
            "assert _rdf.columns == _expected_cols, (",
            "    f'withColumnRenamed listing violated: schema {_rdf.columns} != '",
            "    f'{_expected_cols}; old={_old!r}, new={_new!r}')",
            "",
            "assert len(_r_rows) == len(_q_rows), (",
            "    f'withColumnRenamed listing violated: count {len(_r_rows)} != '",
            "    f'{len(_q_rows)}; old={_old!r}, new={_new!r}')",
            "",
            "# Row equality for this property is value-only: the schema assertion above",
            "# checks the relabeling, while tuple(row) removes top-level field labels",
            "# before comparing bag multiplicities.",
            "_q_vals = [tuple(_row) for _row in _q_rows]",
            "_r_vals = [tuple(_row) for _row in _r_rows]",
            "_ok, _msg = compare_collected(_r_vals, _q_vals)",
            "assert _ok, f'withColumnRenamed listing violated: {_msg}'",
        ]