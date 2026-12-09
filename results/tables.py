"""Summarize the submitted review tables using the bundled CSVs."""

import csv
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
FAMILIES = ("HOE", "UDF", "AggDecomp", "Subsump")
REVIEW_COLUMNS = {
    "Template": "template_review",
    "NoTemp": "no_template_review",
    "GenOnly": "generators_only_review",
}


def read_csv(name):
    with (HERE / name).open(newline="", encoding="utf-8") as file:
        return list(csv.DictReader(file))


def row(*columns):
    print("| " + " | ".join(map(str, columns)) + " |")


def header(title, *columns):
    print(f"\n## {title}\n")
    row(*columns)
    row(*("---" for _ in columns))


def main():
    properties = read_csv("properties.csv")
    proofs = read_csv("proof-review.csv")
    pbt_cost = {(r["family"], r["configuration"]): r["reported_cost_usd_per_property"]
                for r in read_csv("pbt-costs.csv")}

    header("RQ1–RQ2", "Family", "Configuration", "Attempts", "Compiles",
           "Success", "Hallucinated", "USD / attempt")
    overlaps = []
    for family in FAMILIES:
        successes = {}
        for arm in ("Template", "NoTemp"):
            trials = [r for r in proofs if (r["family"], r["configuration"]) == (family, arm)]
            verdicts = {r["task"]: r["review"] for r in trials}
            counts = Counter(verdicts.values())
            successes[arm] = {task for task, result in verdicts.items() if result == "Success"}
            row(family, arm, len(trials), counts["Success"] + counts["Hallucinated"],
                counts["Success"], counts["Hallucinated"], f"{mean(float(r['cost_usd']) for r in trials):.2f}")
        template, no_template = successes["Template"], successes["NoTemp"]
        overlaps.append((family, len(template - no_template), len(template & no_template),
                         len(no_template - template)))
    header("Proof success overlap", "Family", "Template only", "Both", "NoTemp only", "McNemar p")
    overlaps.append(("Total", *(sum(values) for values in zip(*(r[1:] for r in overlaps)))))
    for family, template_only, both, no_template_only in overlaps:
        n = template_only + no_template_only
        p = min(1.0, 2 * sum(comb(n, k) for k in range(min(template_only, no_template_only) + 1)) / 2**n)
        row(family, template_only, both, no_template_only, f"{p:.8g}")

    header("RQ3", "Family", "Configuration", "Non-exec", "NL-mis", "Faithful", "USD / property")
    for family in FAMILIES:
        for arm, column in REVIEW_COLUMNS.items():
            counts = Counter(r[column] for r in properties if r["family"] == family)
            row(family, arm, counts["Non-exec"], counts["NL-mis"], counts["Faithful"], pbt_cost[family, arm])

    flags = tuple(product((False, True), repeat=len(REVIEW_COLUMNS)))
    header("RQ3 faithfulness overlap (Template, NoTemp, GenOnly)", "Family",
           *("".join(str(int(is_faithful)) for is_faithful in f) for f in flags))
    for family in FAMILIES:
        counts = Counter(tuple(r[column] == "Faithful" for column in REVIEW_COLUMNS.values())
                         for r in properties if r["family"] == family)
        row(family, *(counts[f] for f in flags))

    llm_pbt = Counter(r["paper_category"] for r in read_csv("llm-pbt.csv"))
    header("RQ4 LLM-PBT property categories", "Category", "Properties")
    for category, count in llm_pbt.most_common():
        row(category.replace("_", " "), count)

    outcomes = ("Passing", "Failing", "No faithful PBT")
    header("RQ5", "", *outcomes, "Total")
    for proof_outcome in ("Successful proof", "No successful proof", "Total"):
        counts = Counter(r["cross_pbt_outcome"] for r in properties
                         if proof_outcome == "Total" or r["cross_proof_outcome"] == proof_outcome)
        row(proof_outcome, *(counts[o] for o in outcomes), sum(counts.values()))
    followup = Counter(r["cross_proof_followup"] for r in properties if r["cross_proof_followup"])
    header("RQ5 follow-up for passing tests without a successful proof", "Recorded outcome", "Properties")
    for outcome, count in sorted(followup.items()):
        row(outcome.replace("_", " "), count)

    features = Counter(feature for r in properties
                       for feature in r["array_extension_features"].split(";") if feature)
    header("RQ5 array model extensions", "Feature", "Properties")
    row("All array extensions", sum(r["array_model_extension"] == "yes" for r in properties))
    for feature, count in sorted(features.items()):
        row(feature.replace("_", " "), count)


if __name__ == "__main__":
    main()
