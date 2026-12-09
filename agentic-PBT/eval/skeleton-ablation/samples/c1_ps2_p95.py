class StringJsonTopLevelTargetNonNullByGetJsonObject(SimplePairedExpr):
    col_types = ["string"]
    is_bool = True
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.get_json_object({col}, '$.target').isNotNull()"

    def emit_udf_str(self, col: str) -> str:
        src = (
            "def _p95_json_target_nonnull(x):\n"
            "    if x is None:\n"
            "        return None\n"
            "    try:\n"
            "        obj = json.loads(x)\n"
            "    except Exception:\n"
            "        return False\n"
            "    return isinstance(obj, dict) and ('target' in obj) and (obj.get('target') is not None)\n"
        )
        return (
            f"F.udf((lambda _ns: (exec({src!r}, _ns), "
            f"_ns['_p95_json_target_nonnull'])[1])"
            f"({{'json': __import__('json')}}), BooleanType())({col})"
        )