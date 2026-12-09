class WithMetadataRowsEqual(OperatorSpec):
    op_name = "withMetadata"
    min_version = "3.3"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._metadata = {
            "pbt_property": "P32_WithMetadataRowsEqual",
            "pbt_marker": 32,
            "pbt_flag": True,
        }
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _metadata = getattr(self, "_metadata", {
            "pbt_property": "P32_WithMetadataRowsEqual",
            "pbt_marker": 32,
            "pbt_flag": True,
        })
        return [
            f"_metadata = {repr(_metadata)}",
            "",
            "def _run_qr():",
            *indented,
            f"    _base_df = {sink}",
            "    if not _base_df.columns:",
            "        _rows = _base_df.collect()",
            "        return _rows, list(_rows)",
            "    _names = list(_base_df.columns)",
            "    _case_sensitive = spark_session.conf.get(",
            "        'spark.sql.caseSensitive', 'false').lower() == 'true'",
            "    _norms = _names if _case_sensitive else [_n.lower() for _n in _names]",
            "    _col = None",
            "    for _idx, _name in enumerate(_names):",
            "        _simple = bool(_name) and all((_ch.isalnum() or _ch == '_') for _ch in _name)",
            "        if _simple and _norms.count(_norms[_idx]) == 1:",
            "            _col = _name",
            "            break",
            "    if _col is None:",
            "        _safe_names = [f'_pbt_withmetadata_col_{_i}' for _i in range(len(_names))]",
            "        _input_df = _base_df.toDF(*_safe_names)",
            "        _col = _safe_names[0]",
            "    else:",
            "        _input_df = _base_df",
            "    _cached = _input_df.cache()",
            "    try:",
            "        _q = _cached.collect()",
            "        _r = _cached.withMetadata(_col, _metadata).collect()",
            "        return _q, _r",
            "    finally:",
            "        _cached.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_q, _r = _run_qr()",
            "assert len(_r) == len(_q), (",
            "    f'withMetadata rows-equal violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'withMetadata rows-equal violated: {_msg}'",
        ]