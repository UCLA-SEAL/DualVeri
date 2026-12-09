"""Read hit probe IDs from JaCoCo 0.8.11 execution data."""

from pathlib import Path
from typing import BinaryIO


def _read(stream: BinaryIO, size: int) -> bytes:
    data = stream.read(size)
    if len(data) != size:
        raise ValueError("Truncated JaCoCo execution data")
    return data


def _utf_bytes(stream: BinaryIO) -> bytes:
    size = int.from_bytes(_read(stream, 2), "big")
    return _read(stream, size)


def _varint(stream: BinaryIO) -> int:
    value = 0
    for shift in range(0, 32, 7):
        byte = _read(stream, 1)[0]
        value |= (byte & 0x7F) << shift
        if byte < 0x80:
            if value > 0x7FFFFFFF:
                break
            return value
    raise ValueError("Invalid JaCoCo probe count")


def parse_exec(path: str | Path) -> set[tuple[int, int]]:
    """Return hit (class ID, probe index) pairs for the Spark SQL modules."""
    covered = set()
    with Path(path).open("rb") as stream:
        block = stream.read(1)
        if block != b"\x01":
            raise ValueError(f"Missing JaCoCo header in {path}")

        while block:
            if block == b"\x01":
                if _read(stream, 4) != b"\xc0\xc0\x10\x07":
                    raise ValueError(f"Unsupported JaCoCo format in {path}")
            elif block == b"\x10":
                _utf_bytes(stream)
                _read(stream, 16)  # Session timestamps.
            elif block == b"\x11":
                class_id = int.from_bytes(_read(stream, 8), "big")
                name = _utf_bytes(stream)
                count = _varint(stream)
                bits = _read(stream, (count + 7) // 8)
                if name.startswith((b"org/apache/spark/sql/catalyst/", b"org/apache/spark/sql/execution/")):
                    covered.update((class_id, i) for i in range(count) if bits[i // 8] & (1 << (i % 8)))
            else:
                raise ValueError(f"Unknown JaCoCo block {block.hex()} in {path}")
            block = stream.read(1)
    return covered
