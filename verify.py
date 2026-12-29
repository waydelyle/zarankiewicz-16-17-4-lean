#!/usr/bin/env python3
"""End-to-end pure-kernel verification script for zarankiewicz-16-17-4-lean.

Usage:
  python3 verify.py                     # Build, kernel-replay, type-check, and axiom-audit all proofs
  python3 verify.py --regenerate        # Also regenerate all Lean certificates from C++20 and byte-compare
  python3 verify.py --official10-dir D  # Also compile official/Official.lean against yuon145 Official10.olean
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXPECTED_STMT_SHA256 = "310c3a6ed4de4ec0868e881f0d77ad22c26361030f2d19326f2d9cc4e66a3bca"
EXPECTED_UPSTREAM_CHECKER_SHA256 = "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd: list[str], cwd: Path = ROOT, env: dict[str, str] | None = None,
        capture: bool = False) -> subprocess.CompletedProcess[str]:
    print(f"$ {' '.join(cmd)}", flush=True)
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        text=True,
        check=True,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
    )


def check_sources() -> None:
    stmt = ROOT / "LeapsInBounds/Statements/Zarankiewicz.lean"
    digest = sha256_file(stmt)
    if digest != EXPECTED_STMT_SHA256:
        raise SystemExit(
            f"Statement hash mismatch: {digest} != {EXPECTED_STMT_SHA256}"
        )
    print(f"PASS trusted statement SHA-256: {digest}", flush=True)

    forbidden = [
        (re.compile(r"\bsorry\b"), "sorry"),
        (re.compile(r"\bnative_decide\b"), "native_decide"),
        (re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE), "axiom"),
        (re.compile(r"\bimplemented_by\b"), "implemented_by"),
        (re.compile(r"\bunsafe\b"), "unsafe"),
    ]
    lean_files = sorted(
        list((ROOT / "Zarankiewicz1617").rglob("*.lean"))
        + [ROOT / "Zarankiewicz1617.lean"]
        + list((ROOT / "official").rglob("*.lean"))
    )
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        # Strip line comments and block comments before scanning for tokens
        clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        clean = re.sub(r"--.*", "", clean)
        for pat, label in forbidden:
            if pat.search(clean):
                raise SystemExit(f"Forbidden token '{label}' found in {path.relative_to(ROOT)}")
    print(f"PASS source scan ({len(lean_files)} Lean files: zero sorry, zero native_decide, zero axioms)", flush=True)


def check_toolchain() -> None:
    proc = run(["lean", "--version"], capture=True)
    ver = proc.stdout.strip()
    print(ver, flush=True)
    if "version 4.36.0," not in ver:
        raise SystemExit(f"Expected Lean 4.36.0, got: {ver}")


def check_build_and_replay(run_replay: bool = True) -> None:
    t0 = time.monotonic()
    run(["lake", "build", "LeapsInBounds", "Zarankiewicz1617"])
    t_build = time.monotonic() - t0
    print(f"PASS lake build ({t_build:.2f}s)", flush=True)

    t1 = time.monotonic()
    direct = run(["lake", "env", "lean", "official/DirectType.lean"], capture=True)
    print(direct.stdout, end="", flush=True)
    for thm in ("Zarankiewicz1617.upper163_of_upper145", "Zarankiewicz1617.upper181_of_upper145"):
        m = re.search(rf"'{re.escape(thm)}' depends on axioms:\s*\[([^\]]*)\]", direct.stdout)
        if not m:
            raise SystemExit(f"Missing axiom report for {thm}")
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not used.issubset(ALLOWED_AXIOMS):
            raise SystemExit(f"Disallowed axioms for {thm}: {used - ALLOWED_AXIOMS}")
    print(f"PASS DirectType.lean ({time.monotonic() - t1:.2f}s)", flush=True)

    if run_replay:
        t2 = time.monotonic()
        run(["lake", "env", "lean", "--run", "scripts/check_proofs.lean"])
        t_replay = time.monotonic() - t2
        print(f"PASS full kernel replay and type/axiom audit ({t_replay:.2f}s)", flush=True)


def check_official_bridge(official10_dir: Path, exact15_dir: Path | None = None) -> None:
    official10_dir = official10_dir.resolve()
    if not (official10_dir / "Official10.olean").is_file():
        raise SystemExit(f"Official10.olean not found in {official10_dir}")

    checker = ROOT / "scripts/check_lean.lean"
    checker_digest = sha256_file(checker)
    if checker_digest != EXPECTED_UPSTREAM_CHECKER_SHA256:
        raise SystemExit(
            f"Upstream checker hash mismatch: {checker_digest} != {EXPECTED_UPSTREAM_CHECKER_SHA256}"
        )
    print(f"PASS upstream check_lean.lean SHA-256: {checker_digest}", flush=True)

    extra_dirs = [str(official10_dir)]
    if exact15_dir is not None:
        exact15_resolved = exact15_dir.resolve()
        if not (exact15_resolved / "Exact15.olean").is_file():
            raise SystemExit(f"Exact15.olean not found in {exact15_resolved}")
        extra_dirs.append(str(exact15_resolved))
    elif not (official10_dir / "Exact15.olean").is_file():
        # Standard yuon145/zarankiewicz-15-4-lean layout places board-check/ beside work/olean/.
        sibling = official10_dir.parent / "work" / "olean"
        if (sibling / "Exact15.olean").is_file():
            extra_dirs.append(str(sibling))

    env = os.environ.copy()
    lp = run(["lake", "env", "printenv", "LEAN_PATH"], capture=True).stdout.strip().splitlines()[-1]
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(tmp_path), *extra_dirs, lp])
        t0 = time.monotonic()
        run(
            ["lean", "-R", str(ROOT / "official"), "-o", str(tmp_path / "Official.olean"), "official/Official.lean"],
            env=env,
        )
        print(f"PASS compile Official.lean ({time.monotonic() - t0:.2f}s)", flush=True)

        ax_file = tmp_path / "OfficialAxioms.lean"
        ax_file.write_text(
            "import Official\n"
            "#check @Zarankiewicz1617.official_upper163\n"
            "#check @Zarankiewicz1617.official_upper181\n"
            "#print axioms Zarankiewicz1617.official_upper163\n"
            "#print axioms Zarankiewicz1617.official_upper181\n",
            encoding="utf-8",
        )
        ax_proc = run(["lean", str(ax_file)], env=env, capture=True)
        print(ax_proc.stdout, end="", flush=True)
        for thm in ("Zarankiewicz1617.official_upper163", "Zarankiewicz1617.official_upper181"):
            m = re.search(rf"'{re.escape(thm)}' depends on axioms:\s*\[([^\]]*)\]", ax_proc.stdout)
            if not m:
                raise SystemExit(f"Missing axiom report for {thm}")
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
            if not used.issubset(ALLOWED_AXIOMS):
                raise SystemExit(f"Disallowed axioms for {thm}: {used - ALLOWED_AXIOMS}")

        t1 = time.monotonic()
        run(
            ["lean", "--run", "scripts/check_proofs.lean", "--official"],
            env=env,
        )
        print(f"PASS full kernel replay and official type/axiom audit ({time.monotonic() - t1:.2f}s)", flush=True)

        # Invoke verbatim upstream scripts/check_lean.lean checking functions
        # (Cert.ofJson, check, disallowedAxioms) on official_upper163 and official_upper181.
        # Full Environment.replay of Zarankiewicz1617.* and Official already ran above;
        # check_lean.lean's replayProofs assumes no non-LeapsInBounds.Proofs module imports
        # LeapsInBounds.Proofs.*, which does not hold when Exact15 imports Z14129.
        claims = [
            {
                "id": "zarankiewicz-16-4-upper-163",
                "statementModule": "LeapsInBounds.Statements.Zarankiewicz",
                "statement": "LeapsInBounds.Zarankiewicz.UpperBound",
                "args": [16, 4, 163],
                "proofModule": "Official",
                "theorem": "Zarankiewicz1617.official_upper163",
            },
            {
                "id": "zarankiewicz-17-4-upper-181",
                "statementModule": "LeapsInBounds.Statements.Zarankiewicz",
                "statement": "LeapsInBounds.Zarankiewicz.UpperBound",
                "args": [17, 4, 181],
                "proofModule": "Official",
                "theorem": "Zarankiewicz1617.official_upper181",
            },
        ]
        claims_file = tmp_path / "claims.json"
        claims_file.write_text(json.dumps(claims), encoding="utf-8")
        driver = tmp_path / "UpstreamCheck.lean"
        prefix = checker.read_text(encoding="utf-8").split("\ndef main (args : List String)")[0]
        driver.write_text(
            prefix
            + """
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| .userError "usage: UpstreamCheck.lean <input.json>"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let certs ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  initSearchPath (← findSysroot)
  let modules := (certs.map (·.statementModule)).eraseDups ++ (certs.map (·.proofModule)).eraseDups
  let env ← importModules (modules.map ({ module := · })).toArray {}
  let mut errors : List (String × Json) := []
  let mut passed : List Cert := []
  for c in certs do
    match ← check env c with
    | some err => errors := (c.id, toJson err) :: errors
    | none => passed := c :: passed
  let disallowed := disallowedAxioms env (passed.map (·.thm))
  for c in passed do
    if let some axioms := disallowed.get? c.thm then
      errors := (c.id, toJson s!"Proof uses disallowed axioms: {axioms}") :: errors
  IO.println (Json.mkObj errors).compress
  return 0
""",
            encoding="utf-8",
        )
        t2 = time.monotonic()
        proc = run(["lean", "--run", str(driver), str(claims_file)], env=env, capture=True)
        print("Upstream check_lean.lean (check + disallowedAxioms) output:", proc.stdout.strip(), flush=True)
        if json.loads(proc.stdout.strip()) != {}:
            raise SystemExit(f"Upstream check_lean.lean reported errors: {proc.stdout}")
        print(f"PASS upstream check_lean.lean functions ({time.monotonic() - t2:.2f}s)", flush=True)
    print("PASS Official.lean bridge + upstream check_lean.lean", flush=True)


def check_regenerate() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        bin_path = tmp_path / "gen_certs"
        out_dir = tmp_path / "gen"
        run(["c++", "-O3", "-std=c++20", "tools/gen_certs.cpp", "-o", str(bin_path)])
        run([str(bin_path), str(out_dir)])
        checked = 0
        for gen_file in sorted(out_dir.rglob("*.lean")):
            rel = gen_file.relative_to(out_dir)
            repo_file = ROOT / "Zarankiewicz1617" / rel
            if not repo_file.is_file():
                raise SystemExit(f"Missing generated file in repo: {rel}")
            if gen_file.read_bytes() != repo_file.read_bytes():
                raise SystemExit(f"Byte mismatch on regenerated file: {rel}")
            checked += 1
        print(f"PASS C++20 regeneration matched all {checked} generated Lean files byte-for-byte", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--regenerate", action="store_true",
                    help="Recompile tools/gen_certs.cpp and verify byte-identical Lean certificate files")
    ap.add_argument("--official10-dir", type=Path, default=None,
                    help="Directory containing Official10.olean (from yuon145/zarankiewicz-15-4-lean) to verify Official.lean")
    ap.add_argument("--exact15-dir", type=Path, default=None,
                    help="Optional directory containing Exact15.olean if not in --official10-dir or ../work/olean")
    args = ap.parse_args()

    check_toolchain()
    check_sources()
    check_build_and_replay(run_replay=(args.official10_dir is None))
    if args.official10_dir is not None:
        check_official_bridge(args.official10_dir, args.exact15_dir)
    if args.regenerate:
        check_regenerate()
    print("ALL VERIFICATION CHECKS PASSED.", flush=True)


if __name__ == "__main__":
    main()
