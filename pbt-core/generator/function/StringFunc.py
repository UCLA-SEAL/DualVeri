"""
PySpark String Functions.

Each class corresponds to one PySpark SQL string function.
Output type is noted per class: str | int | bool | array<str>.

Version tags follow pyspark.sql.functions documentation.
Functions with version >= 3.0 raise UnsupportedVersionError when the
runtime version is too old.

Reference:
    https://spark.apache.org/docs/latest/api/python/reference/pyspark.sql/functions.html
"""

from typing import List

from generator.function.function import Function
from generator.program.GenContext import GenContext
from generator.expr.columnref import ColumnRef
from generator.shape import (
    StringColumn, IntColumn, BoolColumn, ArrayColumn,
)
from generator.util import sample_from, sample_int, sample_string, sample_bool
from error.Error import UnsupportedVersionError


class StringFunc(Function):
    """Base class for PySpark string functions."""
    pass


# ── Return String ─────────────────────────────────────────────────────────────

class LowerFunc(StringFunc):
    """lower(col) — convert string to lowercase.  v1.3"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LowerFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.lower({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).lower_case"


class UpperFunc(StringFunc):
    """upper(col) — convert string to uppercase.  v1.3"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'UpperFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.upper({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).upper_case"


class InitcapFunc(StringFunc):
    """initcap(col) — capitalise first letter of each word.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'InitcapFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.initcap({self.col.emit_code()})"


class ReverseFunc(StringFunc):
    """reverse(col) — reverse a string.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ReverseFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.reverse({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).reverse"


class TrimFunc(StringFunc):
    """trim(col) — strip leading and trailing whitespace.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'TrimFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.trim({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).trim_string"


class LTrimFunc(StringFunc):
    """ltrim(col) — strip leading whitespace.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LTrimFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.ltrim({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).left_trim"


class RTrimFunc(StringFunc):
    """rtrim(col) — strip trailing whitespace.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RTrimFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.rtrim({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).right_trim"


class RepeatFunc(StringFunc):
    """repeat(col, n) — repeat string n times (n >= 0).  v1.5

    Edge cases: n=0 → empty string; null col → null.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RepeatFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.n = sample_int(0, 4)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.repeat({self.col.emit_code()}, {self.n})"


class SubstringFunc(StringFunc):
    """substring(col, pos, len) — extract substring (1-indexed, SQL convention).  v1.5

    pos=0 is treated the same as pos=1.
    Negative pos counts from end (Spark 3.x).
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'SubstringFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.pos = sample_from([-2, -1, 0, 1, 2, 3, 5])
        self.length = sample_int(1, 5)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.substring({self.col.emit_code()}, {self.pos}, {self.length})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).substring({self.pos}, {self.length})"


class SubstringIndexFunc(StringFunc):
    """substring_index(col, delim, count) — extract before/after Nth delimiter.  v1.5

    count > 0: return left of Nth delimiter.
    count < 0: return right of |count|th delimiter from the end.
    count = 0: return empty string.
    """

    _DELIMS = ['.', ',', '-', '/', ' ', '_', ':']

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'SubstringIndexFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.delim = sample_from(self._DELIMS)
        self.count = sample_from([-2, -1, 0, 1, 2])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.substring_index({self.col.emit_code()}, '{self.delim}', {self.count})"


class LPadFunc(StringFunc):
    """lpad(col, len, pad) — left-pad string to length len.  v1.5

    If len < current length, truncates from the right.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LPadFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.length = sample_int(0, 8)
        self.pad = sample_string(1, 2)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.lpad({self.col.emit_code()}, {self.length}, '{self.pad}')"


class RPadFunc(StringFunc):
    """rpad(col, len, pad) — right-pad string to length len.  v1.5"""

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RPadFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.length = sample_int(0, 8)
        self.pad = sample_string(1, 2)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.rpad({self.col.emit_code()}, {self.length}, '{self.pad}')"


class RegexpReplaceFunc(StringFunc):
    """regexp_replace(col, pattern, replacement) — replace all regex matches.  v1.5"""

    _PATTERNS = [
        ('[aeiou]',  ''),
        ('[0-9]+',   '#'),
        ('\\\\s+',   '_'),
        ('^.',       'X'),
        ('.$',       'Y'),
        ('[A-Z]',    'z'),
    ]

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RegexpReplaceFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.pattern, self.replacement = sample_from(self._PATTERNS)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return (f"F.regexp_replace({self.col.emit_code()}, "
                f"'{self.pattern}', '{self.replacement}')")


class OverlayFunc(StringFunc):
    """overlay(col, replace, pos[, len]) — replace portion of a string.  v3.0

    pos is 1-indexed.  len=-1 replaces exactly len(replace) chars.
    """

    @property
    def version(self) -> str:
        return "3.0"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'OverlayFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.replace = sample_string(1, 3)
        self.pos = sample_int(1, 4)
        self.length = sample_from([-1, 1, 2, 3])
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return (f"F.overlay({self.col.emit_code()}, "
                f"F.lit('{self.replace}'), {self.pos}, {self.length})")


class LeftFunc(StringFunc):
    """left(col, n) — return the leftmost n characters.  v3.3"""

    @property
    def version(self) -> str:
        return "3.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LeftFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.n = sample_int(0, 5)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.left({self.col.emit_code()}, F.lit({self.n}))"


class RightFunc(StringFunc):
    """right(col, n) — return the rightmost n characters.  v3.3"""

    @property
    def version(self) -> str:
        return "3.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'RightFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.n = sample_int(0, 5)
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.right({self.col.emit_code()}, F.lit({self.n}))"


class ReplaceFunc(StringFunc):
    """replace(col, search, replace) — literal (non-regex) string replacement.  v3.5

    Differs from regexp_replace(): no regex interpretation of the search string.
    """

    @property
    def version(self) -> str:
        return "3.5"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ReplaceFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.search = sample_string(1, 2)
        self.replacement = sample_string(0, 2) if sample_bool() else ''
        self.output_column = StringColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return (f"F.replace({self.col.emit_code()}, "
                f"F.lit('{self.search}'), F.lit('{self.replacement}'))")


# ── Return Int ────────────────────────────────────────────────────────────────

class LengthFunc(StringFunc):
    """length(col) — number of characters in the string (bytes for binary).  v1.5

    Returns null for null input.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'LengthFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.length({self.col.emit_code()})"

    def emit_code_flink(self, **kwargs) -> str:
        return f"({self.col.emit_code_flink()}).char_length"


class BitLengthFunc(StringFunc):
    """bit_length(col) — bit length of string/binary column.  v3.3

    For ASCII strings: bit_length = 8 * char_length.
    """

    @property
    def version(self) -> str:
        return "3.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'BitLengthFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.bit_length({self.col.emit_code()})"


class CharLengthFunc(StringFunc):
    """char_length(col) — number of characters (equivalent to length() for strings).  v3.5"""

    @property
    def version(self) -> str:
        return "3.5"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'CharLengthFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.char_length({self.col.emit_code()})"


class OctetLengthFunc(StringFunc):
    """octet_length(col) — byte length of string.  v3.3

    For ASCII strings: octet_length = char_length.
    For multi-byte (UTF-8): octet_length >= char_length.
    """

    @property
    def version(self) -> str:
        return "3.3"

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'OctetLengthFunc':
        if not self.is_supported(ctx.pyspark_version):
            raise UnsupportedVersionError(self.__class__.__name__, self.version, ctx.pyspark_version)
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.octet_length({self.col.emit_code()})"


class AsciiFunc(StringFunc):
    """ascii(col) — ASCII value of the first character.  v1.5

    Returns 0 for empty string; null for null input.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'AsciiFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.ascii({self.col.emit_code()})"


class InstrFunc(StringFunc):
    """instr(col, substr) — 1-indexed position of first occurrence of substr.  v1.5

    Returns 0 if not found; null for null input.  Case-sensitive.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'InstrFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.substr = sample_string(1, 2)
        self.output_column = IntColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.instr({self.col.emit_code()}, '{self.substr}')"


# ── Return Bool ───────────────────────────────────────────────────────────────

class ContainsFunc(StringFunc):
    """col.contains(val) — true if string contains val (Column method).  v1.0

    Returns null for null col.
    Note: F.contains() (function form) is Spark 3.3+; this uses the Column method.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'ContainsFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.value = sample_string(1, 2)
        self.output_column = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"{self.col.emit_code()}.contains('{self.value}')"


class StartsWithFunc(StringFunc):
    """col.startswith(val) — true if string starts with val (Column method).  v1.0

    Returns null for null col.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'StartsWithFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.value = sample_string(1, 2)
        self.output_column = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"{self.col.emit_code()}.startswith('{self.value}')"


class EndsWithFunc(StringFunc):
    """col.endswith(val) — true if string ends with val (Column method).  v1.0

    Returns null for null col.
    """

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'EndsWithFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.value = sample_string(1, 2)
        self.output_column = BoolColumn(name=None, nullable=True)
        return self

    def emit_code(self, **kwargs) -> str:
        return f"{self.col.emit_code()}.endswith('{self.value}')"


# ── Return Array<String> ──────────────────────────────────────────────────────

class SplitFunc(StringFunc):
    """split(col, pattern[, limit]) — split string by regex into array<string>.  v1.5

    limit=-1 (default): split without bound.
    limit=0: same as -1 but drops trailing empty strings.
    limit=n (>0): at most n-1 splits; last element is the remainder.

    Returns null for null input.
    """

    _PATTERNS = ['[,;]', r'\.', r'\s+', '-', '_', '/']

    def decide_parameters(self, ctx: GenContext, from_tables: List[str], **kwargs) -> 'SplitFunc':
        self.col = ColumnRef().decide_parameters(ctx=ctx, from_tables=from_tables, required_types=['string'])
        self.pattern = sample_from(self._PATTERNS)
        self.limit = sample_from([-1, 0, 1, 2, 3])
        self.output_column = ArrayColumn(
            element_type=StringColumn(nullable=True),
            nullable=True,
        )
        return self

    def emit_code(self, **kwargs) -> str:
        return f"F.split({self.col.emit_code()}, '{self.pattern}', {self.limit})"
