"""Inspect a Lean 4.36 export and optionally replay it outside the build tree.

Adapted from the local Jacobsthal H2 Replay-H2.py verifier.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


AXIOMS = {("propext",), ("Classical", "choice"), ("Quot", "sound")}


def audit_targets():
    audit = Path(__file__).resolve().parent / "src" / "FinalAudit.lean"
    prefix = "#print axioms "
    return [
        "RootSieve." + line[len(prefix):].strip()
        for line in audit.read_text(encoding="utf-8").splitlines()
        if line.startswith(prefix)
    ]


def inspect_export(path, targets, expected_hash):
    if not targets or len(targets) != len(set(targets)):
        raise ValueError("Expected a nonempty list of distinct theorem names")
    wanted = {tuple(name.split(".")) for name in targets}
    found = set()
    axioms = set()
    names = [()]
    digest = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0 export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                if obj["in"] != len(names):
                    raise ValueError("Unexpected name index")
                part = obj.get("str", obj.get("num"))
                names.append(names[part["pre"]] + (part.get("str", part.get("i")),))
            elif "axiom" in obj:
                entry = obj["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = obj["thm"]
                name = names[entry["name"]]
                if name in wanted:
                    if name in found or entry["levelParams"] or "value" not in entry:
                        raise ValueError(f"Unexpected declaration {name}")
                    found.add(name)
    if found != wanted or axioms != AXIOMS:
        raise ValueError(f"Missing theorems {wanted - found} or axioms {AXIOMS - axioms}")
    checksum = digest.hexdigest()
    if expected_hash and checksum != expected_hash.lower():
        raise ValueError(f"SHA256 mismatch {checksum}")
    print(f"SHA256 {checksum}")
    print(f"{count} theorem entries including {', '.join(targets)}")
    print("Axioms", ", ".join(sorted(".".join(name) for name in axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("targets", nargs="*", help="Default: all entries in src/FinalAudit.lean")
    parser.add_argument("--sha256")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--checker", default="leanchecker")
    args = parser.parse_args()
    path = args.file.resolve(strict=True)
    checksum = args.sha256
    sidecar = path.with_suffix(".sha256")
    if checksum is None and sidecar.is_file():
        checksum = sidecar.read_text(encoding="ascii").split()[0]
    inspect_export(path, args.targets or audit_targets(), checksum)
    if args.replay:
        checker = shutil.which(args.checker)
        if checker is None:
            raise FileNotFoundError(args.checker)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("LEAN_SRC_PATH", None)
        env["LEAN_NUM_THREADS"] = "1"
        with tempfile.TemporaryDirectory() as empty:
            subprocess.run(
                [str(Path(checker).resolve()), "--from-export", str(path)],
                cwd=empty,
                env=env,
                check=True,
            )


if __name__ == "__main__":
    main()
