class PersistRowsEqual(OperatorSpec):
    op_name = "persist"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        self._storage_level_name = random.choice([
            "DISK_ONLY",
            "MEMORY_ONLY",
            "MEMORY_AND_DISK",
            "DISK_ONLY_2",
            "MEMORY_ONLY_2",
            "MEMORY_AND_DISK_2",
        ])
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "from pyspark import StorageLevel",
            "from pbt.util import compare_collected",
            f"_storage_level = StorageLevel.{self._storage_level_name}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    _persisted = {sink}.persist(_storage_level)",
            "    try:",
            "        return _persisted.collect()",
            "    finally:",
            "        _persisted.unpersist(blocking=True)",
            "",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'persist listing violated: {_msg}'",
        ]