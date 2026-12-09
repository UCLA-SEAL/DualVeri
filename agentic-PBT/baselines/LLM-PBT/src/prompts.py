"""Prompt templates for Baseline 1 and Baseline 2, direct and plan-then-code modes."""

# ── Shared system prompts ─────────────────────────────────────────────────────

SYSTEM_PROMPT = """\
You are an expert in PySpark and property-based testing.
Write a valid, nontrivial property test.
Return ONLY a self-contained Python code block with no explanation.
"""

PLAN_SYSTEM_PROMPT = """\
You are an expert in PySpark and property-based testing.
Produce a structured test plan in plain text. Do NOT write any code.
"""

# ── Shared task text ──────────────────────────────────────────────────────────

TASK_BOUNDARY = """\
Write one Hypothesis-based property test in Python for PySpark.

Goal: assert a nontrivial semantic property of PySpark DataFrame operations. \
If the assertion fails, it should indicate a real Spark behavior issue, not a user mistake.

Requirements:
- Use real PySpark DataFrame APIs. Generate varied input data with Hypothesis.
- Decorate the test function with @given(...) and @settings(max_examples=5, deadline=None).
- Create the SparkSession INSIDE the test function body: \
  SparkSession.builder.master("local[*]").getOrCreate(). Do NOT use @pytest.fixture.
- Do NOT import pytest. The test will be run by calling the function directly.
- Write exactly one top-level test_ function. Do NOT include if __name__ == "__main__" \
  and do NOT call the test function yourself.
- Use bounded generated data.
- The test must contain a meaningful assertion.
"""

_PLAN_TASK_BOUNDARY = """\
Design a plan for a Hypothesis-based PySpark property test.

Goal: assert a nontrivial semantic property of PySpark DataFrame operations. \
If the assertion fails, it should indicate a real Spark behavior issue, not a user mistake.

Your plan must follow this format exactly:

## Property Name
<a short descriptive name>

## Property Type
<what kind of PySpark behavior or invariant this test targets>

## Property Statement
<informal English: what should hold for all generated inputs>

## Preconditions
<schema assumptions or input constraints required for the property to hold; "None" if none>

## PySpark APIs
<the specific DataFrame methods and functions you plan to use>

## Generator Strategy
<Hypothesis strategies: data types, shape, value ranges, size bounds; flag any performance risks>

## Checker Strategy
<how the test decides pass/fail>

## Potential Issues
<foreseeable problems: nonexistent API, trivial property, OOM/timeout risk, etc.; "None" if none>
"""

# ── Baseline 1: Direct AI generation ─────────────────────────────────────────

BASELINE1_PROMPT = TASK_BOUNDARY
BASELINE1_PLAN_PROMPT = _PLAN_TASK_BOUNDARY

# ── Baseline 2: Example-guided AI generation ──────────────────────────────────

BASELINE2_PREAMBLE = """\
Below are examples of PySpark property tests. Use them to understand what a \
good property looks like and how to instantiate one — not as a template to follow.

{examples}

"""


def baseline2_prompt(examples: str) -> str:
    """Build the full B2 direct prompt given a block of human-written example code."""
    return BASELINE2_PREAMBLE.format(examples=examples.strip()) + TASK_BOUNDARY


def baseline2_plan_prompt(examples: str) -> str:
    """Build the B2 planning prompt given a block of human-written example code."""
    return BASELINE2_PREAMBLE.format(examples=examples.strip()) + _PLAN_TASK_BOUNDARY


# ── Plan-then-code: coding phase ─────────────────────────────────────────────

def coding_prompt(plan: str) -> str:
    """Build the coding-phase prompt from a completed plan."""
    return (
        "Based on the following test plan, implement the Hypothesis-based PySpark property test.\n\n"
        + plan.strip()
        + "\n\n"
        + TASK_BOUNDARY
    )
