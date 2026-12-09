"""Fetch each pinned Lake dependency without its full Git history."""

import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
for entry in manifest["packages"]:
    if entry["type"] != "git":
        raise ValueError(f"Unsupported Lake dependency type: {entry['type']}")
    package = Path(manifest["packagesDir"]) / entry["name"]
    subprocess.run(["git", "init", "-q", package], check=True)
    subprocess.run(["git", "remote", "add", "origin", entry["url"]], cwd=package, check=True)
    subprocess.run(["git", "fetch", "--depth=1", "origin", entry["rev"]], cwd=package, check=True)
    subprocess.run(["git", "switch", "--detach", "FETCH_HEAD"], cwd=package, check=True)
