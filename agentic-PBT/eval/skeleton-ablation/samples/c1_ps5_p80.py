class ToSchemaRowsNameAlignedProjectionNullExtended(OperatorSpec):
    op_name = "to"
    min_version = "3.4"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        self._stride = random.choice([2, 3])
        self._offset = random.randrange(self._stride)
        self._reverse = random.choice([True, False])
        self._missing_type_codes = [
            random.choice(["int", "long", "string", "bool", "double"])
            for _ in range(random.randint(1, 3))
        ]
        self._missing_prefix = "__p80_missing_%08x_" % random.randrange(1 << 32)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _stride = getattr(self, "_stride", 2)
        _offset = getattr(self, "_offset", 0)
        _reverse = getattr(self, "_reverse", True)
        _missing_type_codes = getattr(self, "_missing_type_codes", ["int", "string"])
        _missing_prefix = getattr(self, "_missing_prefix", "__p80_missing_")

        return [
            f"_p80_stride = {repr(_stride)}",
            f"_p80_offset = {repr(_offset)}",
            f"_p80_reverse = {repr(_reverse)}",
            f"_p80_missing_type_codes = {repr(_missing_type_codes)}",
            f"_p80_missing_prefix = {repr(_missing_prefix)}",
            "",
            "def _p80_type_from_code(_code):",
            "    if _code == 'int':",
            "        return IntegerType()",
            "    if _code == 'long':",
            "        return LongType()",
            "    if _code == 'string':",
            "        return StringType()",
            "    if _code == 'bool':",
            "        return BooleanType()",
            "    if _code == 'double':",
            "        return DoubleType()",
            "    raise AssertionError(f'unknown P80 type code: {_code}')",
            "",
            "def _p80_make_target_schema(_df):",
            "    _case_sensitive = str(spark_session.conf.get(",
            "        'spark.sql.caseSensitive', 'false')).lower() == 'true'",
            "    def _key(_name):",
            "        return _name if _case_sensitive else _name.lower()",
            "    _fields = list(_df.schema.fields)",
            "    _counts = {}",
            "    for _f in _fields:",
            "        _k = _key(_f.name)",
            "        _counts[_k] = _counts.get(_k, 0) + 1",
            "    _unique_fields = [_f for _f in _fields if _counts[_key(_f.name)] == 1]",
            "    if _unique_fields:",
            "        _start = _p80_offset % len(_unique_fields)",
            "        _present = list(_unique_fields[_start::_p80_stride])",
            "        if not _present:",
            "            _present = [_unique_fields[_start]]",
            "        if _p80_reverse:",
            "            _present = list(reversed(_present))",
            "    else:",
            "        _present = []",
            "    _existing_keys = set(_counts.keys())",
            "    _missing_fields = []",
            "    for _i, _code in enumerate(_p80_missing_type_codes):",
            "        _j = 0",
            "        while True:",
            "            _name = f'{_p80_missing_prefix}{_i}_{_j}'",
            "            _k = _key(_name)",
            "            if _k not in _existing_keys:",
            "                _existing_keys.add(_k)",
            "                break",
            "            _j += 1",
            "        _missing_fields.append(StructField(_name, _p80_type_from_code(_code), True))",
            "    _target_fields = []",
            "    if _missing_fields:",
            "        _target_fields.append(_missing_fields[0])",
            "    for _f in _present:",
            "        _target_fields.append(StructField(_f.name, _f.dataType, _f.nullable, _f.metadata))",
            "    _target_fields.extend(_missing_fields[1:])",
            "    return StructType(_target_fields), set(_f.name for _f in _present)",
            "",
            "def _p80_expected_tuples(_rows, _target_schema, _present_names):",
            "    _out = []",
            "    for _row in _rows:",
            "        _vals = []",
            "        for _field in _target_schema.fields:",
            "            if _field.name in _present_names:",
            "                _vals.append(_row[_field.name])",
            "            else:",
            "                _vals.append(None)",
            "        _out.append(tuple(_vals))",
            "    return _out",
            "",
            "def _run_q():",
            *indented,
            f"    _target_schema, _present_names = _p80_make_target_schema({sink})",
            f"    _rows = {sink}.collect()",
            "    return _target_schema, _p80_expected_tuples(_rows, _target_schema, _present_names)",
            "",
            "def _run_r():",
            *indented,
            f"    _target_schema, _present_names = _p80_make_target_schema({sink})",
            f"    _out = {sink}.to(_target_schema)",
            "    return _target_schema, _out.schema, [tuple(_row) for _row in _out.collect()]",
            "",
            "from pbt.util import compare_collected",
            "_target_q, _q = _run_q()",
            "_target_r, _actual_schema, _r = _run_r()",
            "assert _target_q == _target_r, 'to(schema) check generated inconsistent target schemas'",
            "assert _actual_schema.fieldNames() == _target_r.fieldNames(), (",
            "    f'to(schema) field names/order mismatch: expected {_target_r.fieldNames()}, '",
            "    f'got {_actual_schema.fieldNames()}')",
            "assert len(_r) == len(_q), f'to(schema) row-count mismatch: expected {len(_q)}, got {len(_r)}'",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'to(schema) name-aligned projection/null-extension violated: {_msg}'",
        ]