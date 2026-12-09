"""
Skeleton-ablation sample generator.

Usage:
    OPENAI_API_KEY=sk-... python3 gen_samples.py [--ps 1 2 3 5] [--cond c1 c2 c3] [--cards 1 2 ... 10]

Outputs:
    samples/{cond}_ps{ps}_p{card:02d}.py
    token_log.jsonl  (one JSON line per call)
"""
import argparse
import json
import pathlib
import sys
import time

from prompts import PS_MODULES, extract_code, load_card, MODEL

OUT     = pathlib.Path(__file__).parent / "samples"
DEFAULT_CARDS = list(range(1, 11))   # 1..10


def run_one(ps: str, cond: str, card_n: int, out: pathlib.Path, verbose: bool = True) -> bool:
    out_path = out / f"{cond}_ps{ps}_p{card_n:02d}.py"
    if out_path.exists():
        if verbose:
            print(f"  [skip] {out_path.name} already exists")
        return True

    mod    = PS_MODULES[ps]
    card   = load_card(ps, card_n)
    fn     = getattr(mod, f"{cond}_prompt")
    prompt = fn(card)

    if verbose:
        print(f"\n{'='*60}")
        print(f"  PS{ps} × {cond.upper()}  (card {card_n:02d})")
        print(f"{'='*60}")

    from prompts.common import call
    t0 = time.time()
    try:
        raw, usage = call(prompt)
        elapsed = time.time() - t0
        code = extract_code(raw)
        out_path.write_text(code)

        log_entry = {
            "ps": ps, "cond": cond, "card": card_n,
            "elapsed_s": round(elapsed, 1),
            **usage,
        }
        with (out / "token_log.jsonl").open("a") as f:
            f.write(json.dumps(log_entry) + "\n")

        if verbose:
            print(code[:500])
            tail = f"  ... ({len(code)} chars, saved to {out_path.name})"
            print(tail if len(code) > 500 else f"  (saved to {out_path.name})")
            print(f"  tokens: input={usage['input_tokens']} "
                  f"reasoning={usage['reasoning_tokens']} "
                  f"output={usage['output_tokens']}")
        return True

    except Exception as e:
        print(f"  ERROR: {e}", file=sys.stderr)
        return False


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--ps",    nargs="+", choices=PS_MODULES, default=list(PS_MODULES))
    parser.add_argument("--cond",  nargs="+", choices=["c1", "c2", "c3"], default=["c1", "c2", "c3"])
    parser.add_argument("--cards", nargs="+", type=int, default=DEFAULT_CARDS,
                        help="Property card numbers to generate (default: 1-10)")
    parser.add_argument("--out", type=pathlib.Path, default=OUT)
    args = parser.parse_args()
    if any(not 1 <= card <= 100 for card in args.cards):
        parser.error("card numbers must be between 1 and 100")
    args.out.mkdir(parents=True, exist_ok=True)

    print(f"Model: {MODEL}")
    print(f"PS: {args.ps}  cond: {args.cond}  cards: {args.cards}")
    total = len(args.ps) * len(args.cond) * len(args.cards)
    print(f"Total calls: {total}")

    done = 0
    failed = 0
    for card_n in args.cards:
        for ps in args.ps:
            for cond in args.cond:
                done += 1
                print(f"\n[{done}/{total}]", end="")
                if not run_one(ps, cond, card_n, args.out):
                    failed += 1
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
