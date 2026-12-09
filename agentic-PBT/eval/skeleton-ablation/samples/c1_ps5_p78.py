class WithWatermarkRowsEqual(OperatorSpec):
    op_name = "withWatermark"
    min_version = "2.1"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        delays = [
            "0 seconds",
            "1 second",
            "10 seconds",
            "1 minute",
            "2 hours",
            "3 days",
        ]
        self._delay = "10 seconds"
        try:
            rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
            if rng is not None and hasattr(rng, "choice"):
                self._delay = rng.choice(delays)
        except Exception:
            pass
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        delay = getattr(self, "_delay", "10 seconds")
        return [
            f"_wm_delay = {delay!r}",
            "",
            "def _run_both():",
            *indented,
            "    _wm_col = '__pbt_with_watermark_event_time'",
            f"    _existing_cols = set({sink}.columns)",
            "    _i = 0",
            "    while _wm_col in _existing_cols:",
            "        _i += 1",
            "        _wm_col = f'__pbt_with_watermark_event_time_{_i}'",
            f"    _base = {sink}.withColumn(_wm_col, F.to_timestamp(F.lit('2000-01-01 00:00:00')))",
            "    _base = _base.cache()",
            "    try:",
            "        _q = _base.collect()",
            "        _r = _base.withWatermark(_wm_col, _wm_delay).collect()",
            "    finally:",
            "        _base.unpersist()",
            "    return _q, _r",
            "",
            "from pbt.util import compare_collected",
            "_q, _r = _run_both()",
            "assert len(_r) == len(_q), (",
            "    f'withWatermark rows-equal violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'withWatermark rows-equal violated: {_msg}'",
        ]