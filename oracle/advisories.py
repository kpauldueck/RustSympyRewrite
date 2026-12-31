"""Asks osv.dev (which has the RustSec database) and crates.io about each crate
in Cargo.lock: known security holes, and versions that were withdrawn. Also
says what is newer. It sends the crates' names and versions, nothing else.

    python oracle/advisories.py
"""

import json
import pathlib
import sys
import time
import tomllib
import urllib.request


def ask(url, question=None):
    data = None if question is None else json.dumps(question).encode()
    request = urllib.request.Request(url, data, {"User-Agent": "check-of-dependencies"})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)


def main():
    lock = pathlib.Path(__file__).resolve().parent.parent / "Cargo.lock"
    crates = [p for p in tomllib.loads(lock.read_text())["package"] if "source" in p]
    bad = 0
    for p in crates:
        name, version = p["name"], p["version"]
        package = {"name": name, "ecosystem": "crates.io"}
        found = ask("https://api.osv.dev/v1/query", {"package": package, "version": version})
        about = ask(f"https://crates.io/api/v1/crates/{name}")
        mine = next(v for v in about["versions"] if v["num"] == version)
        notes = [f"{v['id']}: {v.get('summary', '')}" for v in found.get("vulns", [])]
        if mine["yanked"]:
            notes.append("this version was withdrawn")
        bad += len(notes)
        newest = about["crate"]["max_stable_version"]
        print(f"{name} {version} ({mine['created_at'][:10]})", "" if newest == version else f"newest: {newest}")
        for note in notes:
            print(f"    !! {note}")
        time.sleep(1)  # (crates.io asks for no more than one request a second)
    if bad:
        sys.exit(f"{bad} things to look at")
    print("no known holes, no withdrawn versions")


if __name__ == "__main__":
    main()
