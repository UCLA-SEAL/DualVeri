"""OpenAI API calling utilities."""

import os
import time
from pathlib import Path
from typing import Optional

from openai import OpenAI

_KEY_PATH = Path(__file__).parent.parent / "openai.key"
_DEFAULT_MODEL = "gpt-5.5"

# These models use the responses API (not chat completions)
_CODEX_MODELS = {
    "gpt-5.1-codex", "gpt-5.1-codex-max", "gpt-5.1-codex-mini",
    "gpt-5.2-codex", "gpt-5.3-codex",
    "gpt-5.4", "gpt-5.5",
}


def _load_key() -> str:
    key = os.environ.get("OPENAI_API_KEY")
    if key:
        return key.strip()
    if _KEY_PATH.exists():
        return _KEY_PATH.read_text().strip()
    raise RuntimeError(f"No OpenAI key found (checked env and {_KEY_PATH})")


def get_client() -> OpenAI:
    return OpenAI(api_key=_load_key())


def call_llm(
    prompt: str,
    system: Optional[str] = None,
    model: str = _DEFAULT_MODEL,
    temperature: float = 1.0,
    max_tokens: int = 16384,
    reasoning_effort: str = "medium",
    retries: int = 3,
    retry_delay: float = 5.0,
) -> tuple[str, dict]:
    """Call the LLM and return (text, usage_dict).

    usage_dict keys: input_tokens, output_tokens, reasoning_tokens.
    reasoning_tokens is 0 for non-reasoning models or when unavailable.

    Codex/responses-API models use reasoning_effort; chat-completion models ignore it.
    """
    client = get_client()
    last_exc: Optional[Exception] = None

    for attempt in range(retries):
        try:
            if model in _CODEX_MODELS:
                full_input = (system + "\n\n" + prompt) if system else prompt
                resp = client.responses.create(
                    model=model,
                    input=full_input,
                    max_output_tokens=max_tokens,
                    reasoning={"effort": reasoning_effort},
                )
                u = resp.usage
                reasoning_tokens = 0
                if hasattr(u, "output_tokens_details") and u.output_tokens_details:
                    reasoning_tokens = getattr(u.output_tokens_details, "reasoning_tokens", 0) or 0
                usage = {
                    "input_tokens":     u.input_tokens,
                    "output_tokens":    u.output_tokens,
                    "reasoning_tokens": reasoning_tokens,
                }
                return resp.output_text, usage
            else:
                messages = []
                if system:
                    messages.append({"role": "system", "content": system})
                messages.append({"role": "user", "content": prompt})
                resp = client.chat.completions.create(
                    model=model,
                    messages=messages,
                    temperature=temperature,
                    max_tokens=max_tokens,
                )
                u = resp.usage
                usage = {
                    "input_tokens":     u.prompt_tokens,
                    "output_tokens":    u.completion_tokens,
                    "reasoning_tokens": 0,
                }
                return resp.choices[0].message.content, usage
        except Exception as exc:
            last_exc = exc
            if attempt < retries - 1:
                time.sleep(retry_delay * (attempt + 1))
    raise RuntimeError(f"LLM call failed after {retries} attempts") from last_exc
