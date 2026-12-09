class FillNaRowsNullReplaced(OperatorSpec):
    op_name = "fillna"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        kinds = ["string", "int", "bool"]
        modes = ["all", "prefix", "alternate"]

        rng = None
        if ctx is not None:
            rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)

        self._kind_order = kinds[:]
        self._subset_mode = "all"

        try:
            if rng is not None and hasattr(rng, "shuffle"):
                rng.shuffle(self._kind_order)
            if rng is not None and hasattr(rng, "choice"):
                self._subset_mode = rng.choice(modes)
        except Exception:
            self._kind_order = kinds[:]
            self._subset_mode = "all"

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p14_kind_order = {getattr(self, '_kind_order', ['string', 'int', 'bool'])!r}",
            f"_p14_subset_mode = {getattr(self, '_subset_mode', 'all')!r}",
            "",
            "def _p14_safe_subset_name(name):",
            "    if not isinstance(name, str) or not name:",
            "        return False",
            "    if not (name[0].isalpha() or name[0] == '_'):",
            "        return False",
            "    return all(ch.isalnum() or ch == '_' for ch in name)",
            "",
            "def _p14_choose_subset(cols):",
            "    if not cols:",
            "        return []",
            "    if _p14_subset_mode == 'prefix':",
            "        return cols[:max(1, (len(cols) + 1) // 2)]",
            "    if _p14_subset_mode == 'alternate':",
            "        return cols[::2] or cols[:1]",
            "    return cols",
            "",
            "def _p14_fillna_params(df):",
            "    name_counts = {}",
            "    for field in df.schema.fields:",
            "        name_counts[field.name] = name_counts.get(field.name, 0) + 1",
            "",
            "    by_kind = {'string': [], 'int': [], 'bool': []}",
            "    integral_types = {'tinyint', 'smallint', 'int', 'bigint',",
            "                      'byte', 'short', 'integer', 'long'}",
            "",
            "    for name, dtype in df.dtypes:",
            "        if name_counts.get(name, 0) != 1:",
            "            continue",
            "        if not _p14_safe_subset_name(name):",
            "            continue",
            "        base = dtype.lower().split('(')[0]",
            "        if base == 'string':",
            "            by_kind['string'].append(name)",
            "        elif base == 'boolean':",
            "            by_kind['bool'].append(name)",
            "        elif base in integral_types:",
            "            by_kind['int'].append(name)",
            "",
            "    for kind in _p14_kind_order:",
            "        cols = _p14_choose_subset(by_kind.get(kind, []))",
            "        if cols:",
            "            if kind == 'string':",
            "                return '__p14_fill_value__', cols",
            "            if kind == 'bool':",
            "                return True, cols",
            "            return 7, cols",
            "",
            "    return '__p14_fill_value__', []",
            "",
            "def _p14_expected_row(row, schema, value, subset):",
            "    subset = set(subset)",
            "    vals = list(row)",
            "    for i, field in enumerate(schema.fields):",
            "        if field.name in subset and vals[i] is None:",
            "            vals[i] = value",
            "    out = row.__class__(*vals)",
            "    if hasattr(row, '__fields__'):",
            "        out.__fields__ = row.__fields__",
            "    return out",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect(), {sink}.schema, _p14_fillna_params({sink})",
            "",
            "def _run_r():",
            *indented,
            f"    _value, _subset = _p14_fillna_params({sink})",
            f"    return {sink}.fillna(_value, subset=_subset).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q, _schema, (_value, _subset) = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'fillna listing violated: row count changed from {len(_q)} to {len(_r)}; '",
            "    f'value={_value!r}, subset={_subset!r}')",
            "_expected = [_p14_expected_row(row, _schema, _value, _subset) for row in _q]",
            "_ok, _msg = compare_collected(_r, _expected)",
            "assert _ok, (",
            "    f'fillna listing violated for value={_value!r}, subset={_subset!r}: {_msg}')",
        ]