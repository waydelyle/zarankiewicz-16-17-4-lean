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
- `python3 verify.py --official10-dir <DIR>` compiles [`official/Official.lean`](official/Official.lean) against a directory containing `Official10.olean` from `yuon145/zarankiewicz-15-4-lean@bf61568638dc4dde8e34e8462eccf5438e3e4729` (auto-detecting the sibling `work/olean` directory for `Exact15.olean`, or accepting `--exact15-dir`), replays `Official` and all `Zarankiewicz1617.*` modules (`5,910` declarations across `63` proof modules) through `Environment.replay`, verifies `#print axioms` and transitive axiom dependencies for `official_upper163` and `official_upper181`, and runs the verbatim upstream [`scripts/check_lean.lean`](scripts/check_lean.lean) checking functions (`Cert.ofJson`, `check`, and `disallowedAxioms`, SHA-256 `671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd`).
- Recorded end-to-end verification in [`docs/VERIFICATION_LOG.txt`](docs/VERIFICATION_LOG.txt): built `Exact15.olean` (all `3,538` source files) and `Official10.olean` from `yuon145/zarankiewicz-15-4-lean@bf61568638dc4dde8e34e8462eccf5438e3e4729` (`PASS Official10 and Z15BridgeAudit.certified`), then ran `python3 verify.py --official10-dir ../zarankiewicz-15-4-lean/lean/board-check --regenerate` end-to-end on Apple Silicon. Lean 4.36.0 replayed all `5,910` declarations across `63` proof modules in `827.34s`, confirmed `upper163_of_upper145`, `upper181_of_upper145`, `official_upper163`, and `official_upper181` all match `LeapsInBounds.Zarankiewicz.UpperBound` syntactically and by kernel definitional equality with only `[Classical.choice, Quot.sound, propext]` (rejecting all `6` negative controls), passed verbatim upstream `scripts/check_lean.lean` (`check` + `disallowedAxioms` returned `{}` in `132.34s`), and matched all `54` regenerated C++20 Lean files byte-for-byte.

## Quick Reproduction

Prerequisites: `elan` with Lean `v4.36.0` (installed automatically via [`lean-toolchain`](lean-toolchain)), Python 3.11+, and (only for `--regenerate`) a C++20 compiler.

### Implication theorems only

```bash
lake exe cache get
python3 verify.py
```

### Full end-to-end check including `Official10.olean` and `official/Official.lean`

```bash
CACHE="$PWD"
lake exe cache get
lake build LeapsInBounds Zarankiewicz1617
git clone https://github.com/yuon145/zarankiewicz-15-4-lean.git ../zarankiewicz-15-4-lean
git -C ../zarankiewicz-15-4-lean checkout bf61568638dc4dde8e34e8462eccf5438e3e4729
(cd ../zarankiewicz-15-4-lean && python3 -B verify.py inspect && cd lean && python3 -B check.py build --work work -j 1 && python3 -B official/check_bridge.py . work/olean board-check --mathlib-cache "$CACHE")
python3 verify.py --official10-dir ../zarankiewicz-15-4-lean/lean/board-check --regenerate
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
