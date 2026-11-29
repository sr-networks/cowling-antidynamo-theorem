#!/usr/bin/env python3
"""Build the local Lean project and audit every local theorem's axioms."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone


PROJECT = Path(__file__).resolve().parent
EXPECTED_LEAN = "4.35.0"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAIN_THEOREMS = {
    "theorem_1_energy": "Cowling.PhysicalData.classical_energy_from_parabolic_equations",
    "theorem_1_pointwise": "Cowling.PhysicalData.classical_theorem_one",
    "theorem_1_sup_norms": "Cowling.StrongConclusion.field_current_norms",
    "theorem_1_smooth_initial_data": "Cowling.PhysicalData.classical_theorem_one_with_smooth_initial_data",
    "theorem_2_weak_solutions": "Cowling.Weak.weak_theorem_two_on_smooth_conductor",
}


def strip_comments_and_strings(source: str) -> str:
    """Keep code locations while removing nested Lean comments and strings."""
    result: list[str] = []
    index = 0
    depth = 0
    in_string = False
    while index < len(source):
        pair = source[index : index + 2]
        char = source[index]
        if depth:
            if pair == "/-":
                depth += 1
                result.extend("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                result.extend("  ")
                index += 2
            else:
                result.append("\n" if char == "\n" else " ")
                index += 1
        elif in_string:
            result.append("\n" if char == "\n" else " ")
            if char == "\\" and index + 1 < len(source):
                result.append(" ")
                index += 2
            else:
                if char == '"':
                    in_string = False
                index += 1
        elif pair == "/-":
            depth = 1
            result.extend("  ")
            index += 2
        elif pair == "--":
            end = source.find("\n", index)
            if end < 0:
                result.extend(" " * (len(source) - index))
                break
            result.extend(" " * (end - index))
            index = end
        elif char == '"':
            in_string = True
            result.append(" ")
            index += 1
        else:
            result.append(char)
            index += 1
    return "".join(result)


def theorem_names() -> list[str]:
    """Collect the explicit theorem declarations used by these project modules."""
    names: list[str] = []
    for path in sorted((PROJECT / "Cowling").glob("*.lean")):
        code = strip_comments_and_strings(path.read_text())
        if re.search(r"\b(?:sorry|admit)\b", code):
            raise RuntimeError(f"An unfinished proof was found in {path.name}.")
        if re.search(r"^\s*(?:public\s+|private\s+)?(?:axiom|constant)\b", code, re.M):
            raise RuntimeError(f"An added axiom was found in {path.name}.")
        namespaces: list[str] = []
        for line in code.splitlines():
            namespace = re.match(r"\s*namespace\s+([\w.]+)", line)
            end = re.match(r"\s*end\s+([\w.]+)", line)
            declaration = re.match(
                r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private)\s+)?"
                r"(?:theorem|lemma)\s+([\w'.]+)", line
            )
            if namespace:
                namespaces.append(namespace.group(1))
            elif end and namespaces:
                namespaces.pop()
            elif declaration:
                names.append(".".join(namespaces + [declaration.group(1)]))
    if not names:
        raise RuntimeError("No theorem declarations were found to audit.")
    return sorted(set(names))


def environment() -> tuple[str, dict[str, str]]:
    """Use the pinned workspace toolchain when it exists, then try the user's PATH."""
    env = dict(os.environ)
    explicit = env.get("LEAN_TOOLCHAIN_BIN")
    local = PROJECT.parents[1] / "work/lean-tooling/lean-4.35.0-darwin_aarch64/bin"
    selected = Path(explicit) if explicit else local
    if (selected / "lake").is_file():
        env["PATH"] = str(selected) + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env.get("PATH"))
    if lake is None:
        raise RuntimeError(
            "Lean/Lake is unavailable. Install Lean using the official quickstart "
            "or set LEAN_TOOLCHAIN_BIN to the pinned toolchain's bin directory."
        )
    env.setdefault("MATHLIB_CACHE_DIR", str(PROJECT / ".lake/cache"))
    return lake, env


def main() -> int:
    (PROJECT / "verification.json").write_text(json.dumps({
        "build_passed": False,
        "status": "Verification has started and has not yet completed.",
        "full_cowling_pde_theorem_proved": False,
        "weak_energy_pde_theorem_proved": False,
    }, indent=2) + "\n")
    lake, env = environment()
    names = theorem_names()
    missing = set(MAIN_THEOREMS.values()).difference(names)
    if missing:
        raise RuntimeError(f"The audit is missing a main theorem: {sorted(missing)}")
    audit = [
        "module",
        "",
        "import Cowling",
        "",
        "/- This file is generated by check.py from the project's theorem declarations. -/",
        "#check Cowling.NoteTheorem1Target",
        *(f"#check {name}" for name in MAIN_THEOREMS.values()),
        "#check Cowling.EnergyAnalyticEstimates",
        "example : Cowling.Weak.WellPosednessTarget := Cowling.Weak.weak_well_posedness",
        "example : Cowling.Weak.WeakEnergyTheoremTarget := Cowling.Weak.weak_energy_theorem",
        "example : Cowling.Weak.WellPosednessTarget ∧ Cowling.Weak.WeakEnergyTheoremTarget :=",
        "  Cowling.Weak.weak_theorem_two",
        "",
    ]
    audit.extend(f"#print axioms {name}" for name in names)
    (PROJECT / "Audit.lean").write_text("\n".join(audit) + "\n")
    log: list[str] = []

    def run(arguments: list[str]) -> str:
        result = subprocess.run(
            [lake, *arguments], cwd=PROJECT, env=env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        text = result.stdout
        log.append("$ lake " + " ".join(arguments) + "\n" + text)
        (PROJECT / "verification.log").write_text("\n".join(log))
        if result.returncode:
            print(text)
            raise RuntimeError("Lean verification failed; see verification.log.")
        return text

    if not (PROJECT / ".lake/packages/mathlib/lakefile.lean").is_file():
        print("Installing the pinned dependencies and their compiled cache.", flush=True)
        run(["update"])
    version = run(["env", "lean", "--version"]).strip()
    if f"version {EXPECTED_LEAN}," not in version:
        raise RuntimeError(f"The pinned Lean version was not selected: {version}")
    print("Building the Lean project.", flush=True)
    run(["build"])
    print(f"Auditing {len(names)} theorem declarations.", flush=True)
    output = run(["env", "lean", "Audit.lean"])
    if "sorryAx" in output:
        raise RuntimeError("The axiom audit found an unfinished proof.")
    axioms: set[str] = set()
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output, re.S):
        axioms.update(x.strip() for x in group.split(",") if x.strip())
    if axioms - STANDARD_AXIOMS:
        raise RuntimeError(f"The audit found unexpected axioms: {sorted(axioms - STANDARD_AXIOMS)}")
    for name in names:
        if f"'{name}'" not in output:
            raise RuntimeError(f"The audit did not report theorem {name}.")
    source_paths = [PROJECT / "Cowling.lean", PROJECT / "Audit.lean"]
    source_paths += sorted((PROJECT / "Cowling").glob("*.lean"))
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    revisions = {package["name"]: package["rev"] for package in manifest["packages"] if package["type"] == "git"}
    report = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean": version,
        "mathlib_revision": revisions["mathlib"],
        "elliptic_regularity_revision": revisions["elliptic_regularity"],
        "build_passed": True,
        "audited_theorem_count": len(names),
        "axioms": sorted(axioms),
        "contains_sorryAx": False,
        "full_cowling_pde_theorem_proved": True,
        "classical_theorem1_proved": True,
        "main_theorems": MAIN_THEOREMS,
        "classical_scalar_theorem_with_explicit_hypotheses_proved": True,
        "classical_parabolic_energy_theorem_proved": True,
        "weak_well_posedness_proved": True,
        "weak_energy_pde_theorem_proved": True,
        "status": "Theorem 1 gives classical energy decay from time zero and pointwise field and conductor current decay from time two. The higher solution derivatives for the pointwise estimate are confined to the conductor. The pointwise bound extends to time zero for compatible smooth data. Theorem 2 gives existence, uniqueness, uniform energy decay and the signed cavity balances for the global finite-energy Faraday problem.",
        "theorems": names,
        "source_sha256": {
            str(path.relative_to(PROJECT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in source_paths
        },
    }
    (PROJECT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: build and axiom audit for {len(names)} theorems.")
    print("Lean checked both classical decay conclusions of Theorem 1 and the global finite-energy Theorem 2.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        (PROJECT / "verification.json").write_text(json.dumps({
            "build_passed": False,
            "status": "Verification failed.",
            "error": str(error),
            "full_cowling_pde_theorem_proved": False,
            "weak_energy_pde_theorem_proved": False,
        }, indent=2) + "\n")
        print(f"Verification failed: {error}", file=sys.stderr)
        raise SystemExit(1)
