"""
Shared helpers for all PS × condition prompt builders.
"""
import pathlib
from openai import OpenAI

# ── Config ────────────────────────────────────────────────────────────────────

MODEL             = "gpt-5.5"
REASONING_EFFORT  = "medium"
PYSPARK_VERSION   = "4.1.1"
ASSETS_DIR        = pathlib.Path(__file__).parent.parent / "assets"

SYSTEM_PROMPT = (
    "You are a research engineer specialising in PySpark semantics "
    "and property-based testing. Follow instructions precisely."
)

# ── Shared prompt building blocks ─────────────────────────────────────────────

def preamble(card: str) -> str:
    return (
        f"You are writing a PySpark property-based test. Your task is to implement "
        f"a test for the following property. The test will be run on PySpark {PYSPARK_VERSION}.\n\n"
        f"--- PROPERTY CARD ---\n{card}\n---------------------"
    )


def c2_suffix() -> str:
    """NoTemp (C2) instructions — identical across all PS."""
    return """\
Implement a Python class named Impl with a single method:

class Impl:
    def get_program(self, seed: int) -> str: ...

STRICT REQUIREMENTS:
- get_program(seed) receives an integer seed from the caller and must embed it into the returned code to control all randomness. The same seed must always produce the same test; different seeds must produce different tests.
- The returned string is a complete, self-contained, executable Python script. When executed, it tests the property for EXACTLY ONE randomly generated trial (one random input + one random workload) and raises AssertionError if the property is violated.
- Do NOT include a loop over multiple trials inside the returned code. The caller is responsible for calling get_program(seed) with different seeds to obtain multiple independent tests.
- The returned code must NOT call exec() or import get_program. It is a plain, flat script.
- You may use any standard Python or PySpark APIs. No pbt-core imports.
- The pipeline must not depend on row ordering (avoid first() or limit() without explicit orderBy).
- Keep input data small: at most 10 rows.

Output ONLY the class definition. No explanation."""


# ── API call ──────────────────────────────────────────────────────────────────

_client = None


def _get_client() -> OpenAI:
    global _client
    if _client is None:
        _client = OpenAI()
    return _client


def call(prompt: str) -> tuple[str, dict]:
    """Returns (content, usage_dict).

    usage_dict keys: prompt_tokens, output_tokens, reasoning_tokens, total_tokens
    """
    resp = _get_client().chat.completions.create(
        model=MODEL,
        messages=[
            {"role": "developer", "content": SYSTEM_PROMPT},
            {"role": "user",      "content": prompt},
        ],
        reasoning_effort=REASONING_EFFORT,
    )
    content = resp.choices[0].message.content.strip()
    u = resp.usage
    reasoning = 0
    if u.completion_tokens_details:
        reasoning = getattr(u.completion_tokens_details, "reasoning_tokens", 0) or 0
    output = u.completion_tokens - reasoning  # pure generated text, excluding reasoning
    usage = {
        "input_tokens":     u.prompt_tokens,
        "reasoning_tokens": reasoning,
        "output_tokens":    output,
        "total_tokens":     u.total_tokens,
    }
    return content, usage


def extract_code(text: str) -> str:
    """Strip markdown fences if present."""
    if "```" not in text:
        return text
    lines = text.splitlines()
    in_block, out = False, []
    for line in lines:
        if line.startswith("```"):
            in_block = not in_block
            continue
        if in_block:
            out.append(line)
    return "\n".join(out)


def load_card(ps: str, n: int) -> str:
    """Load a property card from assets/PS{ps}/property{n:02d}.md."""
    path = ASSETS_DIR / f"PS{ps}" / f"property{n:02d}.md"
    return path.read_text().strip()
