class CheckpointRowsEqual(OperatorSpec):
    op_name = "checkpoint"
    min_version = "2.1"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "import tempfile",
            "import shutil",
            "from pbt.util import compare_collected",
            "",
            "_checkpoint_dir = tempfile.mkdtemp(prefix='pbt_checkpoint_rows_equal_')",
            "spark_session.sparkContext.setCheckpointDir(_checkpoint_dir)",
            "",
            "def _run_pair():",
            *indented,
            f"    _base_df = {sink}.cache()",
            "    try:",
            "        _q = _base_df.collect()",
            "        _r = _base_df.checkpoint(eager=True).collect()",
            "        return _q, _r",
            "    finally:",
            "        _base_df.unpersist()",
            "",
            "try:",
            "    _q, _r = _run_pair()",
            "    assert len(_r) == len(_q), (",
            "        f'checkpoint listing violated: count {len(_r)} != {len(_q)}')",
            "    _ok, _msg = compare_collected(_r, _q)",
            "    assert _ok, f'checkpoint listing violated: {_msg}'",
            "finally:",
            "    shutil.rmtree(_checkpoint_dir, ignore_errors=True)",
        ]