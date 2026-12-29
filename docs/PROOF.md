# Proof Overview and Formalization Architecture

This document summarizes the mathematical proofs and Lean 4.36.0 formalization of:

- `z(16, 16; 4, 4) <= 163` (from `z(15, 15; 4, 4) <= 145`)
- `z(17, 17; 4, 4) <= 181` (from `z(16, 16; 4, 4) <= 163`, hence from `z(15, 15; 4, 4) <= 145`)

Developed, independently audited, and formalized in Lean 4 with AI agents GPT-6.3-Astra and Gemini Neon under waydelyle's direction.

## 1. Trusted Statement

The trusted target file `LeapsInBounds/Statements/Zarankiewicz.lean` is copied verbatim from `daniel-munro/leaps-in-bounds` (`formal/LeapsInBounds/Statements/Zarankiewicz.lean`, SHA-256 `310c3a6ed4de4ec0868e881f0d77ad22c26361030f2d19326f2d9cc4e66a3bca`). It defines:

- `LeapsInBounds.Zarankiewicz.HasAllOnes t M`: existence of `t` rows and `t` columns whose intersection in `M : Fin n -> Fin n -> Bool` is all `true`.
- `LeapsInBounds.Zarankiewicz.ones M`: total number of `true` entries in `M`.
- `LeapsInBounds.Zarankiewicz.UpperBound n t k`: every `K_{t,t}`-free `n x n` Boolean matrix satisfies `ones M <= k`.

`Zarankiewicz1617.Main` proves the two unconditional implication theorems:

- `Zarankiewicz1617.upper163_of_upper145 : LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 -> LeapsInBounds.Zarankiewicz.UpperBound 16 4 163`
- `Zarankiewicz1617.upper181_of_upper145 : LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 -> LeapsInBounds.Zarankiewicz.UpperBound 17 4 181`

`official/Official.lean` composes both implications directly (with no conversion lemmas or tactics) with `Zarankiewicz15.official_upper145 : LeapsInBounds.Zarankiewicz.UpperBound 15 4 145` from `yuon145/zarankiewicz-15-4-lean` (commit `bf61568638dc4dde8e34e8462eccf5438e3e4729`, `lean/optional/Official10.lean`) to expose:

- `Zarankiewicz1617.official_upper163 : LeapsInBounds.Zarankiewicz.UpperBound 16 4 163`
- `Zarankiewicz1617.official_upper181 : LeapsInBounds.Zarankiewicz.UpperBound 17 4 181`

## 2. Elementary Combinatorial Foundations (`Zarankiewicz1617/Basic.lean`)

`Basic.lean` establishes:

1. **Equivalence with rectangular matrices (`rectUpper_iff_upperBound`)** and transpose symmetry (`transpose_free`, `transpose_weight`).
2. **Row/column deletion (`grow_rows`, `del_row_col_sum`)**:
   - From `z(15, 15; 4, 4) <= 145`: `z(15, 16; 4, 4) <= floor(16 * 145 / 15) = 154`. Therefore any `K_{4,4}`-free `16 x 16` matrix of weight `164` has minimum row and column degree at least `164 - 154 = 10`.
   - From `z(16, 16; 4, 4) <= 163`: `z(16, 17; 4, 4) <= floor(17 * 163 / 16) = 173`. Therefore any `K_{4,4}`-free `17 x 17` matrix of weight `182` has minimum row and column degree at least `182 - 173 = 9`. Moreover, deleting any row `i` and column `j` leaves at most `163` ones, so `rowDeg i + colDeg j >= 182 - 163 = 19`; in particular, either all rows or all columns have minimum degree at least `10`.
3. **Weight trimming (`trim_ones`)**: any `K_{4,4}`-free matrix of weight `>= W` can be trimmed to weight `= W` while preserving `K_{4,4}`-freeness.
4. **Double-counting bounds (`common2_bound`, `common3_bound`, `sum_four_rows_le`, `quad_incidence_bound`)**:
   - Two distinct rows share at most `k` common ones where `C(k, 4) <= 3 * C(n - 2, 2)` and `k * (delta - 2) <= 3 * C(n - 2, 2)` (at `n = 16, delta = 10`, this gives `k <= 9`).
   - Three distinct rows share at most `k` common ones where `k * (delta - 3) <= 3 * (n - 3)` (at `n = 16, delta = 10`, `k <= 5`; at `n = 17`, `(sumTake 3 - 34) * (minOtherDeg - 3) <= 42`).
   - Any four rows of a `K_{4,4}`-free `17 x 17` matrix have degree sum at most `54` (`3 * 17 + 3 = 54`, since any column with 4 ones contributes 4 and at most 3 such columns exist).
   - For any subset `H` of rows, `sum_j C(|N(j) cap H|, 4) <= 3 * C(|H|, 4)`.

## 3. Order 16 Proof (`Zarankiewicz1617/Order16.lean`)

Assume for contradiction that a `K_{4,4}`-free `16 x 16` matrix `M` has weight `164`. By `z(15, 16; 4, 4) <= 154`, every row and column has degree `>= 10`.

1. **Computational Lemma 1 (`lemma1_16`)**: Any 11 neighbors of a pivot row cannot have column-degree sum `>= 111` (equivalently, the `11 x 15` residual projection on the 15 non-pivot rows cannot have total load `>= 100`).
   - Certified by `Walk16` (`55,221` branch nodes, `33,398` explicit row/column permutation symmetry cuts, `33` terminal projections in `Terminals16.lean`) and `Comp16` (`341` cover nodes refuting all `33` terminal projections).
2. **Every neighbor of a high line has degree exactly 10 (`neighbor_colDeg_eq_ten`)**:
   - If a row `p` has degree `>= 11`, take 11 of its neighbors including any given neighbor `j`. All 11 neighbors have degree `>= 10`, and their sum is `<= 110` by Lemma 1, so every one of the 11 neighbors has degree exactly `10`.
3. **Pure-arithmetic refutation (`no_weight_164`, eliminating any `load = 99` search)**:
   - Let `H` be the set of rows of degree `>= 11` and `K` the set of columns of degree `>= 11`. Since total weight is `164 = 16 * 10 + 4`, we have `sum_{i in H} (rowDeg i - 10) = 4`, so `1 <= |H|, |K| <= 4`.
   - Neither `|H|` nor `|K|` can equal `1`: if `|H| = 1`, the unique high row has degree `14` and all 14 of its neighbors have degree `10`. Deleting this row leaves 15 rows summing to `150`, of which at least 126 ones lie in the 14 neighbor columns. Taking 3 rows with large overlap inside those 14 columns yields at least 6 common neighbors, contradicting `common3_bound` (`k <= 5`).
   - By transpose symmetry, assume `2 <= |H| <= |K| <= 4`. Every row in `H` avoids all columns in `K`, so its neighbors lie inside the `16 - |K|` columns of degree `10`. By `common2_bound`, any two distinct rows in `H` share at most `9` neighbors, so `rowDeg r1 + rowDeg r2 <= (16 - |K|) + 9 = 25 - |K|`.
   - Case `|H| = 2`: `|K| >= 2`, so `rowDeg r1 + rowDeg r2 <= 23`, contradicting `rowDeg r1 + rowDeg r2 = 24`.
   - Case `|H| = 3`: `|K| >= 3`, so each pair among the 3 rows sums to `<= 22`, hence `2 * (d1 + d2 + d3) <= 66`, contradicting `2 * 34 = 68`.
   - Case `|H| = 4`: `|K| = 4`, so two distinct rows of degree `>= 11` sum to `>= 22 > 21 = 25 - 4`. Contradiction.

## 4. Order 17 Proof (`Zarankiewicz1617/Order17.lean`, `Zarankiewicz1617/Degrees17.lean`)

Assume for contradiction that a `K_{4,4}`-free `17 x 17` matrix `M` has weight `182`. By `z(16, 16; 4, 4) <= 163` and `z(16, 17; 4, 4) <= 173`, every line has degree `>= 9` and (up to transpose) all columns have degree `>= 10`.

1. **Computational Lemma 3 (`lemma3_17`)**: Any 11 neighbors of a pivot row cannot have column-degree sum `>= 117` (equivalently, residual load `>= 106` on the `11 x 16` projection).
   - Certified by `Walk17` (`64,877` branch nodes, `38,868` explicit symmetry cuts, `486` terminal projections in `Terminals17.lean`) and `Comp17` (`1,329` cover nodes refuting all `486` terminal projections).
2. **High-line missed-weight inequality (`high_row_missed_bound`)**:
   - Sorting the neighbors of any row `i` with `rowDeg i >= 11` in descending column degree, the top 11 sum to `<= 116`, which forces every remaining neighbor to have degree `<= 10`. Hence the sum of column degrees on `N(i)` is at most `10 * rowDeg i + 6`.
   - Taking complements gives `6 + sum_{j not in N(i)} (17 - colDeg j) <= 7 * (17 - rowDeg i)`.
   - By transpose symmetry, every high column (`colDeg j >= 11`) must miss at least `t = findT(A)` high rows, where `findT(A)` is the smallest prefix count whose excess `sum (rowDeg - 10)` reaches `6`.
3. **Pure-`Nat` degree-pair elimination (`Degrees17.lean`)**:
   - Let `A` (sorted descending, min `>= 9`, sum `182`, top-4 `<= 54`) and `B` (sorted descending, min `>= 10`, sum `182`, top-4 `<= 54`) be the row and column degree sequences.
   - `Degrees17.lean` exhaustively generates all valid sequences `A` (`genProfiles 9 17 29 8`) and `B` (`genProfiles 10 17 12 7`, verified equal to the 65-element constant `p10DataLit` by `decide +kernel`), filters pairs by the top-3 common-neighbor inequality `(sumTake 3 A - 34) * (min B - 3) <= 42` and symmetrically for `B`, and checks feasibility of the high-row incidence counts `x_j` (number of high rows missed by column `j`) in both directions `(A, B)` and `(B, A)`.
   - Each direction is refuted either by a Chvatal-type degree cut or by one of 9 explicit pure-`Nat` Lagrangian dual quadruples `(S, a, b, mu)`:
     `(1, 0, 18, 4)`, `(0, 0, 7, 1)`, `(1, 0, 108, 20)`, `(3, 0, 16, 4)`, `(1, 0, 17, 3)`, `(1, 0, 50, 10)`, `(0, 0, 6, 1)`, `(1, 0, 6, 1)`, `(1, 1, 0, 0)`.
   - Every surviving pair is refuted by `all_pairs17_impossible : checkAllPairs17 = true := by decide +kernel`, with soundness proved in `no_feasible_degree_pair`.

## 5. Pure-Kernel Certificate Checking (`Projection.lean`, `Complete.lean`, `BitTables.lean`)

All computational checks run strictly inside the Lean 4 kernel (`decide +kernel`, zero `native_decide`):

- **Bitwise acceleration via GMP `Nat` (`BitTables.lean`, `Lookup4.lean`, `Lookup6.lean`, `Lookup8.lean`)**:
  - Lean 4's kernel implements `Nat.land`, `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`, and `Nat.testBit` using GMP big-integer primitives.
  - Each candidate 11-bit row pattern is indexed into a 2048-bit `Nat` validity mask `V`. Precomputed 2048-bit masks (`BitTables.lean`) prune incompatible patterns in `O(1)` kernel big-integer operations whenever a triple of rows shares `>= 4` columns.
- **Walk certificate verification (`Projection.lean`)**:
  - `checkWalk` verifies an explicit search tree (`Walk`) starting from the canonical root tasks (`795` tasks for `n = 16`, `713` tasks for `n = 17`).
  - Each `.cut rowPerm colPerm` node proves that the current partial matrix maps under the explicit permutation `(rowPerm, colPerm)` to a lexicographically strictly earlier canonical prefix, so by well-founded induction (`checkWalk_sound`) any full solution reduces to a previously explored branch.
  - Each `.term idx` node proves that the finished 11-row projection equals `terminals[idx]`.
- **Completion refutation (`Complete.lean`)**:
  - Given a terminal `11 x n` projection, `checkComp` checks an explicit branch-and-cover refutation tree (`CompTree`) over all remaining `n - 11` rows.
  - Each `.cover rects children` node lists explicit `4 x 4` forbidden rectangles (`rects`) that block every row candidate not present in `children`, together with a degree/load pruning check proving no valid completion exists.
- **Reproducibility (`tools/gen_certs.cpp`)**:
  - All generated certificate modules (`Terminals16.lean`, `Terminals17.lean`, `Comp16/*`, `Walk16/*`, `Comp17/*`, `Walk17/*`) are deterministically emitted by the standalone C++20 program `tools/gen_certs.cpp` and verified byte-for-byte via `python3 verify.py --regenerate`.
