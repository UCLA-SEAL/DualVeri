class StringSoundexAsciiLetters(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda s: None if s is None else "
            "(lambda m: "
            "(lambda t: '' if t == '' else "
            "(lambda r: t[0] + (r[1] + '000')[:3])("
            "__import__('functools').reduce("
            "lambda st, ch: "
            "st if m[ch] is None else "
            "(m[ch], st[1] + (m[ch] if (m[ch] != '0' and m[ch] != st[0] and len(st[1]) < 3) else '')),"
            "t[1:],"
            "(m[t[0]], '')"
            ")"
            "))(''.join(c.upper() for c in s if ('A' <= c <= 'Z') or ('a' <= c <= 'z')))"
            ")({"
            "'A':'0','E':'0','I':'0','O':'0','U':'0','Y':'0',"
            "'B':'1','F':'1','P':'1','V':'1',"
            "'C':'2','G':'2','J':'2','K':'2','Q':'2','S':'2','X':'2','Z':'2',"
            "'D':'3','T':'3',"
            "'L':'4',"
            "'M':'5','N':'5',"
            "'R':'6',"
            "'H':None,'W':None"
            "}), StringType())"
            f"({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.soundex(F.regexp_replace({col}, '[^A-Za-z]', ''))"