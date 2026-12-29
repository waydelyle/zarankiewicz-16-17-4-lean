# zarankiewicz-16-17-4-lean

Lean 4 (`v4.36.0`) kernel-checked proofs of two Zarankiewicz upper bounds:

- `z(16, 16; 4, 4) <= 163` (from `z(15, 15; 4, 4) <= 145`)
- `z(17, 17; 4, 4) <= 181` (from `z(15, 15; 4, 4) <= 145`)

Developed, independently audited, and formalized in Lean 4 with AI agents GPT-6.3-Astra and Gemini Neon under waydelyle's direction.

## Main Theorems

The trusted statement file [`LeapsInBounds/Statements/Zarankiewicz.lean`](LeapsInBounds/Statements/Zarankiewicz.lean) is copied verbatim from [`daniel-munro/leaps-in-bounds`](https://github.com/daniel-munro/leaps-in-bounds) (`formal/LeapsInBounds/Statements/Zarankiewicz.lean`, SHA-256 `310c3a6ed4de4ec0868e881f0d77ad22c26361030f2d19326f2d9cc4e66a3bca`).

### Unconditional Implication Theorems (`Zarankiewicz1617/Main.lean`)

Verified end-to-end through the Lean 4.36.0 kernel (`decide +kernel` and `Environment.replay`), with zero `sorry`, zero `native_decide`, zero custom axioms, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
Zarankiewicz1617.upper163_of_upper145 :
  LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 ->
  LeapsInBounds.Zarankiewicz.UpperBound 16 4 163

Zarankiewicz1617.upper181_of_upper145 :
  LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 ->
  LeapsInBounds.Zarankiewicz.UpperBound 17 4 181
```

Direct syntactic type matching (no conversion lemmas or tactics) is checked in [`official/DirectType.lean`](official/DirectType.lean).

### Composed Bounds with `z(15, 15; 4, 4) <= 145` (`official/Official.lean`)

[`official/Official.lean`](official/Official.lean) imports `Official10` from [`yuon145/zarankiewicz-15-4-lean`](https://github.com/yuon145/zarankiewicz-15-4-lean/blob/bf61568638dc4dde8e34e8462eccf5438e3e4729/lean/optional/Official10.lean) (commit `bf61568638dc4dde8e34e8462eccf5438e3e4729`, attested in `leaps-in-bounds` as `zarankiewicz-15-4-upper-145`) and applies `upper163_of_upper145` and `upper181_of_upper145` directly to `Zarankiewicz15.official_upper145`:

```lean
Zarankiewicz1617.official_upper163 :
  LeapsInBounds.Zarankiewicz.UpperBound 16 4 163

Zarankiewicz1617.official_upper181 :
  LeapsInBounds.Zarankiewicz.UpperBound 17 4 181
```

## Verification Scope

- `python3 verify.py` verifies the Lean 4.36.0 toolchain, checks the trusted statement SHA-256, scans all Lean source files for forbidden tokens (`sorry`, `native_decide`, `axiom`, `implemented_by`, `unsafe`), builds `LeapsInBounds` and `Zarankiewicz1617`, runs `official/DirectType.lean`, and runs [`scripts/check_proofs.lean`](scripts/check_proofs.lean) to replay every declaration across all `Zarankiewicz1617.*` modules through `Environment.replay`, check types against `LeapsInBounds.Zarankiewicz.UpperBound` (with negative controls), and walk transitive axiom dependencies directly.
- `python3 verify.py --regenerate` recompiles [`tools/gen_certs.cpp`](tools/gen_certs.cpp) and verifies that all generated Lean certificate files (`Terminals16.lean`, `Terminals17.lean`, `Comp16/*`, `Walk16/*`, `Comp17/*`, `Walk17/*`) match byte-for-byte.
- `python3 verify.py --official10-dir <DIR>` compiles [`official/Official.lean`](official/Official.lean) against a directory containing `Official10.olean` from `yuon145/zarankiewicz-15-4-lean@bf61568638dc4dde8e34e8462eccf5438e3e4729`, replays `Official` and all `Zarankiewicz1617.*` modules through the kernel, and checks `official_upper163` and `official_upper181` with the verbatim upstream [`scripts/check_lean.lean`](scripts/check_lean.lean) from `daniel-munro/leaps-in-bounds`.
- Note on `Official10.olean` and recorded runtimes: local verification recorded in [`docs/VERIFICATION_LOG.txt`](docs/VERIFICATION_LOG.txt) built and kernel-replayed 100% of `Zarankiewicz1617` (`5,908` declarations across `62` proof modules in `1,229.23s` on Apple Silicon, `upper163_of_upper145` and `upper181_of_upper145` depending only on `[propext, Classical.choice, Quot.sound]`), verified byte-identical C++20 regeneration of all `54` generated Lean files in `36s`, and tested `official/Official.lean` plus upstream `scripts/check_lean.lean` against an interface stub matching `yuon145/zarankiewicz-15-4-lean@bf61568638dc4dde8e34e8462eccf5438e3e4729` (`lean/optional/Official10.lean`) without re-running `yuon145`'s 4-hour `Board15.ndjson` replay. Note also that `verify.py` received a one-line `-R official` fix in `check_official_bridge` (used only with `--official10-dir`) after the main `python3 verify.py` replay run; no Lean source file or `scripts/check_proofs.lean` changed after the replay.

## Quick Reproduction

Prerequisites: `elan` with Lean `v4.36.0` (installed automatically via [`lean-toolchain`](lean-toolchain)), Python 3, and (only for `--regenerate`) a C++20 compiler.

```bash
lake exe cache get
python3 verify.py
```

Optional checks:

```bash
python3 verify.py --regenerate
python3 verify.py --official10-dir /path/to/yuon145-official10-oleans
```

## Repository Layout

- `LeapsInBounds/Statements/Zarankiewicz.lean`: verbatim trusted statement from `daniel-munro/leaps-in-bounds`.
- `Zarankiewicz1617/Basic.lean`: rectangular/square equivalence, deletion bounds, weight trimming, and double-counting inequalities.
- `Zarankiewicz1617/LookupCommon.lean`, `Lookup4.lean`, `Lookup6.lean`, `Lookup8.lean`, `BitTables.lean`: GMP-backed 2048-bit `Nat` masks for pure-kernel pruning.
- `Zarankiewicz1617/Projection.lean`: walk-tree checker (`checkWalk`) and well-founded soundness theorem (`no_heavy_marked11`).
- `Zarankiewicz1617/Complete.lean`: terminal completion refutation checker (`checkComp`) and soundness theorem (`checkTerminalRange_sound`).
- `Zarankiewicz1617/Terminals16.lean`, `Comp16/*`, `Walk16/*`, `Order16.lean`: proof of `upper163_of_upper145`.
- `Zarankiewicz1617/Terminals17.lean`, `Comp17/*`, `Walk17/*`, `Degrees17.lean`, `Order17.lean`: proof of `upper181_of_upper163`.
- `Zarankiewicz1617/Main.lean`: exports `upper163_of_upper145` and `upper181_of_upper145`.
- `official/DirectType.lean`: direct syntactic type and `#print axioms` audit.
- `official/Official.lean`: direct composition with `Zarankiewicz15.official_upper145`.
- `scripts/check_lean.lean`: verbatim upstream Lean checker from `daniel-munro/leaps-in-bounds`.
- `scripts/check_proofs.lean`: kernel replay (`Environment.replay`), type check, negative controls, and transitive axiom walk.
- `tools/gen_certs.cpp`: deterministic C++20 generator for all Lean certificate shards.
- `docs/PROOF.md`: mathematical proof summary and architecture.
- `docs/VERIFICATION_LOG.txt`: recorded verification output from `python3 verify.py`.

## License

MIT License (see [`LICENSE`](LICENSE)). Upstream MIT-licensed files from `daniel-munro/leaps-in-bounds` (`LeapsInBounds/Statements/Zarankiewicz.lean` and `scripts/check_lean.lean`) retain their original copyright notice.
