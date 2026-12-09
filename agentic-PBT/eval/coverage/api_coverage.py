"""
API coverage: count unique DataFrame ops and SQL functions across test files.

Extracts via static AST analysis (Python) or regex (SQL):
  - DataFrame method calls: df.filter(), df.groupBy(), df.join(), etc.
    Detected as: any .method() call whose receiver is not `F` / `T` / `W`
  - SQL function calls: F.count(), F.sum(), etc.
    Detected as: calls on the `F` namespace (imported as `from pyspark.sql import functions as F`)
  - SQL queries (--sql-queries): extracts function calls and clause types from raw SQL

Usage:
    python api_coverage.py --files path/to/code*.py
    python api_coverage.py --jsonl path/to/results.jsonl --code-key code
    python api_coverage.py --trial-dirs path/to/b1_plan_55_medium_dedup/trial_*
    python api_coverage.py --sql-queries path/to/queries.sql
    python api_coverage.py --help

Output: JSON with unique_df_ops, unique_sql_funcs, per-file breakdown.
"""
from __future__ import annotations

import ast
import argparse
import json
import pathlib
import re
import sys
from collections import Counter


# ── Known PySpark DataFrame / Column methods ──────────────────────────────────

_PYSPARK_DF_OPS = {
    # DataFrame transformations
    "select", "filter", "where", "withColumn", "withColumnRenamed", "drop",
    "groupBy", "groupby", "agg", "pivot", "rollup", "cube",
    "join", "crossJoin", "unionAll", "union", "unionByName",
    "intersect", "intersectAll", "subtract", "exceptAll",
    "sort", "orderBy", "sortWithinPartitions",
    "distinct", "dropDuplicates", "limit", "sample", "sampleBy",
    "repartition", "repartitionByRange", "coalesce",
    "cache", "persist", "unpersist",
    "alias", "toDF",
    "explode", "explode_outer",
    "fillna", "fill", "dropna", "drop_duplicates", "replace",
    "withWatermark", "hint",
    "createOrReplaceTempView", "createTempView", "createGlobalTempView",
    "write", "show",
    # DataFrame actions
    "collect", "take", "first", "count", "toPandas",
    "foreach", "foreachPartition",
    "createDataFrame",
    # Column methods
    "cast", "alias", "asc", "desc",
    "asc_nulls_first", "asc_nulls_last", "desc_nulls_first", "desc_nulls_last",
    "isNull", "isNotNull", "isNaN",
    "isin", "between",
    "startswith", "endswith", "like", "rlike", "contains", "substr",
    "when", "otherwise",
    "eqNullSafe", "bitwiseAND", "bitwiseOR", "bitwiseXOR",
    "getItem", "getField",
    "over",
}

# ── AST extraction ────────────────────────────────────────────────────────────

# Names bound to the F / T / W namespace imports in typical PySpark tests
_F_ALIASES = {"F", "functions"}
_T_ALIASES = {"T", "types"}
_W_ALIASES = {"W", "Window"}
_SPARK_ALIASES = {"spark", "spark_session", "ss"}


def _collect_f_aliases(tree: ast.AST) -> set[str]:
    """Find all names bound to pyspark.sql.functions."""
    aliases: set[str] = set(_F_ALIASES)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if "functions" in alias.name:
                    aliases.add(alias.asname or alias.name.split(".")[-1])
        elif isinstance(node, ast.ImportFrom):
            if node.module and "functions" in node.module:
                for alias in node.names:
                    aliases.add(alias.asname or alias.name)
    return aliases


def extract_api(code: str) -> tuple[set[str], set[str]]:
    """Return (df_ops, sql_funcs) sets for a code string."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return set(), set()

    f_aliases = _collect_f_aliases(tree)
    df_ops: set[str] = set()
    sql_funcs: set[str] = set()

    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        func = node.func
        if not isinstance(func, ast.Attribute):
            continue
        method = func.attr
        receiver = func.value

        # F.xxx() → SQL function
        if isinstance(receiver, ast.Name) and receiver.id in f_aliases:
            sql_funcs.add(method)
            continue

        # Skip T.xxx() and W.xxx() (type constructors / Window specs)
        if isinstance(receiver, ast.Name) and receiver.id in (_T_ALIASES | _W_ALIASES):
            continue

        # DataFrame op whitelist — only known PySpark DataFrame / Column methods
        if method in _PYSPARK_DF_OPS:
            df_ops.add(method)

    return df_ops, sql_funcs


# ── Main ──────────────────────────────────────────────────────────────────────

def analyze_files(code_sources: list[tuple[str, str]]) -> dict:
    """
    code_sources: [(label, code_str), ...]
    Returns summary dict.
    """
    all_df_ops: set[str] = set()
    all_sql_funcs: set[str] = set()
    per_file: list[dict] = []
    df_op_counts: Counter = Counter()
    sql_func_counts: Counter = Counter()

    for label, code in code_sources:
        df_ops, sql_funcs = extract_api(code)
        all_df_ops |= df_ops
        all_sql_funcs |= sql_funcs
        df_op_counts.update(df_ops)
        sql_func_counts.update(sql_funcs)
        per_file.append({"label": label, "df_ops": sorted(df_ops), "sql_funcs": sorted(sql_funcs)})

    return {
        "n_files": len(code_sources),
        "unique_df_ops": sorted(all_df_ops),
        "n_unique_df_ops": len(all_df_ops),
        "unique_sql_funcs": sorted(all_sql_funcs),
        "n_unique_sql_funcs": len(all_sql_funcs),
        "df_op_freq": dict(df_op_counts.most_common(50)),
        "sql_func_freq": dict(sql_func_counts.most_common(50)),
        "per_file": per_file,
    }


# ── SQL query analysis ────────────────────────────────────────────────────────

# SQL clause/structural operation keywords (ordered longest-first to avoid partial match)
_SQL_CLAUSES = [
    "FULL OUTER JOIN", "LEFT OUTER JOIN", "RIGHT OUTER JOIN",
    "FULL JOIN", "LEFT JOIN", "RIGHT JOIN", "INNER JOIN", "CROSS JOIN", "NATURAL JOIN",
    "GROUP BY", "ORDER BY", "UNION ALL", "EXCEPT ALL", "INTERSECT ALL",
    "UNION", "EXCEPT", "INTERSECT",
    "HAVING", "WHERE", "LIMIT", "WINDOW", "OVER",
]


def extract_sql_api(query: str) -> tuple[set[str], set[str]]:
    """Return (sql_funcs, clauses) for a single SQL query string.

    sql_funcs: function-call names (word followed by '('), e.g. CAST, COUNT, DATE_ADD.
    clauses:   structural SQL operations matched from _SQL_CLAUSES list.
    """
    qu = query.upper()

    # Functions: word( pattern, excluding pure SQL keywords
    _SQL_KW = {"SELECT", "FROM", "AS", "ON", "WITH", "NOT", "AND", "OR", "IN", "IS",
               "CASE", "WHEN", "THEN", "ELSE", "END", "BETWEEN", "LIKE", "RLIKE",
               "DISTINCT", "ALL", "NULLS", "FIRST", "LAST", "ASC", "DESC", "BY"}
    sql_funcs: set[str] = set()
    for m in re.finditer(r'\b([A-Z_][A-Z0-9_]*)\s*\(', qu):
        name = m.group(1)
        if name not in _SQL_KW:
            sql_funcs.add(name.lower())

    # Clauses
    clauses: set[str] = set()
    for cl in _SQL_CLAUSES:
        if re.search(r'\b' + cl.replace(" ", r"\s+") + r'\b', qu):
            clauses.add(cl)

    return sql_funcs, clauses


def analyze_sql_queries(queries: list[str]) -> dict:
    """Aggregate SQL API coverage across a list of query strings."""
    all_funcs: set[str] = set()
    all_clauses: set[str] = set()
    func_counts: Counter = Counter()
    clause_counts: Counter = Counter()
    per_query: list[dict] = []

    for i, q in enumerate(queries):
        funcs, clauses = extract_sql_api(q)
        all_funcs |= funcs
        all_clauses |= clauses
        func_counts.update(funcs)
        clause_counts.update(clauses)
        per_query.append({"query": i, "sql_funcs": sorted(funcs), "clauses": sorted(clauses)})

    return {
        "n_queries": len(queries),
        "unique_sql_funcs": sorted(all_funcs),
        "n_unique_sql_funcs": len(all_funcs),
        "unique_clauses": sorted(all_clauses),
        "n_unique_clauses": len(all_clauses),
        "sql_func_freq": dict(func_counts.most_common(50)),
        "clause_freq": dict(clause_counts.most_common()),
        "per_query": per_query,
    }


# ── Main ──────────────────────────────────────────────────────────────────────

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--files", nargs="+", help="Python source files to analyze")
    src.add_argument("--jsonl", help="JSONL file; use --code-key to select field")
    src.add_argument("--trial-dirs", nargs="+", help="Trial directories containing code.py")
    src.add_argument("--sql-queries", help="SQL file with one query per line (CometFuzz format)")
    parser.add_argument("--code-key", default="code", help="Key in JSONL records containing code (default: code)")
    parser.add_argument("--out", default=None, help="Output JSON path (default: stdout)")
    args = parser.parse_args()

    if args.sql_queries:
        lines = pathlib.Path(args.sql_queries).read_text().splitlines()
        queries = [q.strip() for q in lines if q.strip()]
        result = analyze_sql_queries(queries)
    else:
        code_sources: list[tuple[str, str]] = []

        if args.files:
            for f in args.files:
                p = pathlib.Path(f)
                code_sources.append((p.name, p.read_text()))

        elif args.jsonl:
            with open(args.jsonl) as fh:
                for i, line in enumerate(fh):
                    rec = json.loads(line)
                    code = rec.get(args.code_key, "")
                    if code:
                        code_sources.append((f"line_{i}", code))

        elif args.trial_dirs:
            for d in args.trial_dirs:
                p = pathlib.Path(d) / "code.py"
                if p.exists():
                    code_sources.append((str(p.parent.name), p.read_text()))

        result = analyze_files(code_sources)

    out_str = json.dumps(result, indent=2)
    if args.out:
        pathlib.Path(args.out).write_text(out_str)
        print(f"[api_coverage] → {args.out}")
    else:
        print(out_str)


if __name__ == "__main__":
    main()
