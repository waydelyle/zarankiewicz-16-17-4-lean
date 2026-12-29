import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Data.Fintype.BigOperators

/-!
Core definitions and elementary combinatorial lemmas for Zarankiewicz numbers
with forbidden `4 x 4` all-one submatrices:
- Equivalence between rectangular `RectUpper n n t k` and `LeapsInBounds.Zarankiewicz.UpperBound n t k`
- Transpose invariance and row/column deletion (`grow_rows`)
- Weight trimming (`trim_ones`)
- Double-counting bounds for 2, 3, 4 rows and `h`-row quadruple incidences
-/

namespace Zarankiewicz1617.Basic

open LeapsInBounds.Zarankiewicz

/-- Self-contained Finset sum monotonicity over `ℕ`. -/
theorem sum_le_sum_nat {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem sum_const_nat {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) :
    (∑ _x ∈ s, c) = s.card * c := by
  rw [Finset.sum_const]
  rfl

theorem mul_sum_nat {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) (f : α → ℕ) :
    c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ih]

theorem sum_mul_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (c : ℕ) :
    (∑ x ∈ s, f x) * c = ∑ x ∈ s, f x * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mul, ih]

/-- A rectangular `r x c` Boolean matrix has a `t x t` all-one submatrix. -/
def RectHasAllOnes {r c : ℕ} (t : ℕ) (M : Fin r → Fin c → Bool) : Prop :=
  ∃ A : Finset (Fin r), ∃ B : Finset (Fin c),
    A.card = t ∧ B.card = t ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = true

/-- Number of `true` entries in row `i`. -/
def rowDeg {r c : ℕ} (M : Fin r → Fin c → Bool) (i : Fin r) : ℕ :=
  (Finset.univ.filter fun j : Fin c => M i j = true).card

/-- Number of `true` entries in column `j`. -/
def colDeg {r c : ℕ} (M : Fin r → Fin c → Bool) (j : Fin c) : ℕ :=
  (Finset.univ.filter fun i : Fin r => M i j = true).card

/-- Total number of `true` entries in `M`. -/
def rectWeight {r c : ℕ} (M : Fin r → Fin c → Bool) : ℕ :=
  ∑ i : Fin r, rowDeg M i

/-- Rectangular Zarankiewicz upper bound `z(r, c; t, t) <= k`. -/
def RectUpper (r c t k : ℕ) : Prop :=
  ∀ M : Fin r → Fin c → Bool, ¬ RectHasAllOnes t M → rectWeight M ≤ k

theorem rowDeg_eq_sum {r c : ℕ} (M : Fin r → Fin c → Bool) (i : Fin r) :
    rowDeg M i = ∑ j : Fin c, if M i j = true then 1 else 0 := by
  unfold rowDeg
  rw [Finset.card_filter]

theorem colDeg_eq_sum {r c : ℕ} (M : Fin r → Fin c → Bool) (j : Fin c) :
    colDeg M j = ∑ i : Fin r, if M i j = true then 1 else 0 := by
  unfold colDeg
  rw [Finset.card_filter]

theorem rowDeg_le {r c : ℕ} (M : Fin r → Fin c → Bool) (i : Fin r) :
    rowDeg M i ≤ c := by
  unfold rowDeg
  calc (Finset.univ.filter fun j : Fin c => M i j = true).card
      ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_filter_le _ _
    _ = c := by rw [Finset.card_univ, Fintype.card_fin]

theorem colDeg_le {r c : ℕ} (M : Fin r → Fin c → Bool) (j : Fin c) :
    colDeg M j ≤ r := by
  unfold colDeg
  calc (Finset.univ.filter fun i : Fin r => M i j = true).card
      ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
    _ = r := by rw [Finset.card_univ, Fintype.card_fin]

theorem rectWeight_eq_sum_colDeg {r c : ℕ} (M : Fin r → Fin c → Bool) :
    rectWeight M = ∑ j : Fin c, colDeg M j := by
  unfold rectWeight
  simp_rw [rowDeg_eq_sum, colDeg_eq_sum]
  rw [Finset.sum_comm]

theorem rectWeight_eq_ones {n : ℕ} (M : Fin n → Fin n → Bool) :
    rectWeight M = ones M := by
  unfold rectWeight ones
  simp_rw [rowDeg_eq_sum]
  rw [Finset.card_filter, Fintype.sum_prod_type]

theorem rectHasAllOnes_iff {n : ℕ} (t : ℕ) (M : Fin n → Fin n → Bool) :
    RectHasAllOnes t M ↔ HasAllOnes t M := Iff.rfl

theorem rectUpper_iff_upperBound (n t k : ℕ) :
    RectUpper n n t k ↔ UpperBound n t k := by
  unfold RectUpper UpperBound
  simp only [rectHasAllOnes_iff, rectWeight_eq_ones]

/-- Transpose of a Boolean matrix. -/
def transpose {r c : ℕ} (M : Fin r → Fin c → Bool) : Fin c → Fin r → Bool :=
  fun j i => M i j

theorem transpose_free {r c t : ℕ} {M : Fin r → Fin c → Bool}
    (h : ¬ RectHasAllOnes t M) : ¬ RectHasAllOnes t (transpose M) := by
  rintro ⟨B, A, hB, hA, hM⟩
  exact h ⟨A, B, hA, hB, fun i hi j hj => hM j hj i hi⟩

theorem transpose_rowDeg {r c : ℕ} (M : Fin r → Fin c → Bool) (j : Fin c) :
    rowDeg (transpose M) j = colDeg M j := rfl

theorem transpose_colDeg {r c : ℕ} (M : Fin r → Fin c → Bool) (i : Fin r) :
    colDeg (transpose M) i = rowDeg M i := rfl

theorem transpose_weight {r c : ℕ} (M : Fin r → Fin c → Bool) :
    rectWeight (transpose M) = rectWeight M := by
  rw [rectWeight_eq_sum_colDeg]
  rfl

theorem rectUpper_transpose {r c t k : ℕ} (h : RectUpper r c t k) :
    RectUpper c r t k := by
  intro M hM
  rw [← transpose_weight M]
  exact h (transpose M) (transpose_free hM)

/-- Delete row `i` from `M`. -/
def delRow {r c : ℕ} (M : Fin (r + 1) → Fin c → Bool) (i : Fin (r + 1)) :
    Fin r → Fin c → Bool :=
  fun a b => M (i.succAbove a) b

theorem delRow_free {r c t : ℕ} {M : Fin (r + 1) → Fin c → Bool} (i : Fin (r + 1))
    (h : ¬ RectHasAllOnes t M) : ¬ RectHasAllOnes t (delRow M i) := by
  rintro ⟨A, B, hA, hB, hM⟩
  refine h ⟨A.map (Fin.succAboveEmb i), B, (Finset.card_map _).trans hA, hB, ?_⟩
  intro x hx j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  exact hM a ha j hj

theorem rectWeight_delRow {r c : ℕ} (M : Fin (r + 1) → Fin c → Bool) (i : Fin (r + 1)) :
    rectWeight M = rowDeg M i + rectWeight (delRow M i) := by
  unfold rectWeight
  rw [Fin.univ_succAbove r i, Finset.sum_cons, Finset.sum_map]
  rfl

/-- Row deletion recurrence: if `z(r, c; t) <= k` and `(r + 1) * k < r * (l + 1)`,
then `z(r + 1, c; t) <= l`. -/
theorem grow_rows {r c t k l : ℕ} (h : RectUpper r c t k)
    (harith : (r + 1) * k < r * (l + 1)) : RectUpper (r + 1) c t l := by
  intro M hM
  have hpt : ∀ i : Fin (r + 1), rectWeight M ≤ rowDeg M i + k := by
    intro i
    rw [rectWeight_delRow M i]
    exact Nat.add_le_add_left (h (delRow M i) (delRow_free i hM)) (rowDeg M i)
  have hsum : (∑ _i : Fin (r + 1), rectWeight M) ≤ ∑ i : Fin (r + 1), (rowDeg M i + k) :=
    sum_le_sum_nat fun i _ => hpt i
  rw [sum_const_nat, Finset.card_univ, Fintype.card_fin,
    Finset.sum_add_distrib, sum_const_nat, Finset.card_univ, Fintype.card_fin] at hsum
  change (r + 1) * rectWeight M ≤ rectWeight M + (r + 1) * k at hsum
  have hlim : r * rectWeight M ≤ (r + 1) * k := by
    rw [Nat.succ_mul] at hsum
    omega
  by_contra hgt
  have h1 : r * (l + 1) ≤ r * rectWeight M := Nat.mul_le_mul_left r (by omega)
  omega

theorem upper_15_16_of_145 (h : UpperBound 15 4 145) : RectUpper 15 16 4 154 :=
  rectUpper_transpose (grow_rows ((rectUpper_iff_upperBound 15 4 145).mpr h) (by decide))

theorem upper_16_17_of_163 (h : UpperBound 16 4 163) : RectUpper 16 17 4 173 :=
  rectUpper_transpose (grow_rows ((rectUpper_iff_upperBound 16 4 163).mpr h) (by decide))

/-- Delete one `true` entry at `(i0, j0)`. -/
def clearCell {r c : ℕ} (M : Fin r → Fin c → Bool) (i0 : Fin r) (j0 : Fin c) :
    Fin r → Fin c → Bool :=
  fun i j => if i = i0 ∧ j = j0 then false else M i j

theorem clearCell_free {r c t : ℕ} {M : Fin r → Fin c → Bool}
    (h : ¬ RectHasAllOnes t M) (i0 : Fin r) (j0 : Fin c) :
    ¬ RectHasAllOnes t (clearCell M i0 j0) := by
  rintro ⟨A, B, hA, hB, hM⟩
  refine h ⟨A, B, hA, hB, fun i hi j hj => ?_⟩
  have h1 := hM i hi j hj
  unfold clearCell at h1
  split at h1
  · contradiction
  · exact h1

theorem clearCell_weight {r c : ℕ} (M : Fin r → Fin c → Bool) (i0 : Fin r) (j0 : Fin c)
    (h : M i0 j0 = true) :
    rectWeight (clearCell M i0 j0) + 1 = rectWeight M := by
  have hrow : ∀ i : Fin r, rowDeg (clearCell M i0 j0) i + (if i = i0 then 1 else 0) = rowDeg M i := by
    intro i
    simp_rw [rowDeg_eq_sum]
    by_cases hi : i = i0
    · subst hi
      simp only [↓reduceIte]
      have hsub : ∀ j : Fin c,
          (if clearCell M i j0 i j = true then 1 else 0) + (if j = j0 then 1 else 0) =
          (if M i j = true then 1 else 0) := by
        intro j
        unfold clearCell
        by_cases hj : j = j0
        · subst hj; simp [h]
        · simp [hj]
      have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hsub j)
      rw [Finset.sum_add_distrib] at this
      have h1 : (∑ j : Fin c, if j = j0 then 1 else 0) = 1 := by simp
      rw [h1] at this
      exact this
    · simp only [hi, ↓reduceIte, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro j _
      unfold clearCell
      simp [hi]
  unfold rectWeight
  have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hrow i)
  rw [Finset.sum_add_distrib] at this
  have h1 : (∑ i : Fin r, if i = i0 then 1 else 0) = 1 := by simp
  rw [h1] at this
  exact this

/-- Any `K_{t,t}`-free matrix of weight `>= k` can be trimmed to exact weight `k`. -/
theorem trim_ones {r c t : ℕ} {M : Fin r → Fin c → Bool} (h : ¬ RectHasAllOnes t M)
    {k : ℕ} (hk : k ≤ rectWeight M) :
    ∃ M' : Fin r → Fin c → Bool, ¬ RectHasAllOnes t M' ∧ rectWeight M' = k := by
  generalize hd : rectWeight M - k = d
  induction d generalizing M with
  | zero => exact ⟨M, h, by omega⟩
  | succ d ih =>
    have hpos : 0 < rectWeight M := by omega
    have hex_row : ∃ i : Fin r, 0 < rowDeg M i := by
      by_contra hall
      have hz : rectWeight M = 0 := by
        unfold rectWeight
        exact Finset.sum_eq_zero fun i _ => by
          by_contra hne
          exact hall ⟨i, Nat.pos_of_ne_zero hne⟩
      omega
    obtain ⟨i0, hi0⟩ := hex_row
    unfold rowDeg at hi0
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hi0
    have hM0 : M i0 j0 = true := (Finset.mem_filter.mp hj0).2
    have hw := clearCell_weight M i0 j0 hM0
    exact ih (clearCell_free h i0 j0) (by omega) (by omega)

/-- Minimum row degree from rectangular upper bound. -/
theorem min_rowDeg_of_del {r c t k w : ℕ} {M : Fin (r + 1) → Fin c → Bool}
    (hfree : ¬ RectHasAllOnes t M) (hu : RectUpper r c t k) (hw : w ≤ rectWeight M)
    (i : Fin (r + 1)) : w - k ≤ rowDeg M i := by
  have hd := rectWeight_delRow M i
  have hle := hu (delRow M i) (delRow_free i hfree)
  omega

/-- Minimum column degree from rectangular upper bound. -/
theorem min_colDeg_of_del {r c t k w : ℕ} {M : Fin r → Fin (c + 1) → Bool}
    (hfree : ¬ RectHasAllOnes t M) (hu : RectUpper r c t k) (hw : w ≤ rectWeight M)
    (j : Fin (c + 1)) : w - k ≤ colDeg M j := by
  have htr : w ≤ rectWeight (transpose M) := by rw [transpose_weight]; exact hw
  exact min_rowDeg_of_del (transpose_free hfree) (rectUpper_transpose hu) htr j

/-- Deleting one row and one column leaves an `n x n` submatrix of weight `>= w - rowDeg i - colDeg j`. -/
theorem del_row_col_sum {n t k : ℕ} {M : Fin (n + 1) → Fin (n + 1) → Bool}
    (hfree : ¬ RectHasAllOnes t M) (hu : UpperBound n t k)
    (i : Fin (n + 1)) (j : Fin (n + 1)) :
    rectWeight M ≤ rowDeg M i + colDeg M j + k := by
  let M1 := delRow M i
  let M2 : Fin n → Fin n → Bool := fun a b => M1 a (j.succAbove b)
  have hfree2 : ¬ RectHasAllOnes t M2 := by
    rintro ⟨A, B, hA, hB, hM2⟩
    refine delRow_free i hfree ⟨A, B.map (Fin.succAboveEmb j), hA, (Finset.card_map _).trans hB, ?_⟩
    intro a ha y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hM2 a ha b hb
  have hw2 : rectWeight M2 ≤ k :=
    ((rectUpper_iff_upperBound n t k).mpr hu) M2 hfree2
  have hcol1 : colDeg M1 j ≤ colDeg M j := by
    simp_rw [colDeg_eq_sum]
    have hsum : (∑ a : Fin (n + 1), if M a j = true then 1 else 0) =
        (if M i j = true then 1 else 0) + ∑ a : Fin n, if M1 a j = true then 1 else 0 := by
      rw [Fin.univ_succAbove n i, Finset.sum_cons, Finset.sum_map]
      rfl
    omega
  have hw1 : rectWeight M1 = colDeg M1 j + rectWeight M2 := by
    rw [rectWeight_eq_sum_colDeg M1, rectWeight_eq_sum_colDeg M2]
    rw [Fin.univ_succAbove n j, Finset.sum_cons, Finset.sum_map]
    rfl
  have hwr : rectWeight M = rowDeg M i + rectWeight M1 := rectWeight_delRow M i
  omega

/-- Any 4 distinct rows in a `K_{4,4}`-free matrix share at most 3 columns. -/
theorem common4_le_three {r c : ℕ} {M : Fin r → Fin c → Bool} (hfree : ¬ RectHasAllOnes 4 M)
    {A : Finset (Fin r)} (hA : A.card = 4) :
    (Finset.univ.filter fun j : Fin c => ∀ i ∈ A, M i j = true).card ≤ 3 := by
  by_contra hgt
  have hge : 4 ≤ (Finset.univ.filter fun j : Fin c => ∀ i ∈ A, M i j = true).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
  exact hfree ⟨A, B, hA, hBcard, fun i hi j hj => (Finset.mem_filter.mp (hBsub hj)).2 i hi⟩

/-- Top-4 row degree sum bound: any 4 distinct rows have degree sum `<= 3 * c + 3`. -/
theorem sum_four_rows_le {r c : ℕ} {M : Fin r → Fin c → Bool} (hfree : ¬ RectHasAllOnes 4 M)
    {A : Finset (Fin r)} (hA : A.card = 4) :
    ∑ i ∈ A, rowDeg M i ≤ 3 * c + 3 := by
  let S : Finset (Fin c) := Finset.univ.filter fun j => ∀ i ∈ A, M i j = true
  have hScard : S.card ≤ 3 := common4_le_three hfree hA
  have hsum_eq : ∑ i ∈ A, rowDeg M i = ∑ j : Fin c, (A.filter fun i => M i j = true).card := by
    simp_rw [rowDeg_eq_sum, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsum_eq]
  have hpt : ∀ j : Fin c,
      (A.filter fun i => M i j = true).card ≤ 3 + (if j ∈ S then 1 else 0) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      have : (A.filter fun i => M i j = true).card ≤ A.card := Finset.card_filter_le _ _
      omega
    · simp only [hj, ↓reduceIte, Nat.add_zero]
      have hex : ∃ i0 ∈ A, M i0 j ≠ true := by
        by_contra hall
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i hi => by
          by_contra hne; exact hall ⟨i, hi, hne⟩⟩)
      obtain ⟨i0, hi0, hfalse⟩ := hex
      have hss : A.filter (fun i => M i j = true) ⊆ A.erase i0 := by
        intro i hi
        have ⟨hiA, hM⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact hfalse hM, hiA⟩
      have hle := Finset.card_le_card hss
      rw [Finset.card_erase_of_mem hi0, hA] at hle
      exact hle
  have htot := sum_le_sum_nat fun j (_ : j ∈ Finset.univ) => hpt j
  rw [Finset.sum_add_distrib, sum_const_nat, Finset.card_univ, Fintype.card_fin,
    ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at htot
  omega

/-- Three-row common columns bound: if `A` has 3 distinct rows and every column in `S`
(a subset of their common columns) has degree `>= delta`, then `S.card * (delta - 3) <= 3 * (r - 3)`. -/
theorem common3_bound {r c delta : ℕ} {M : Fin r → Fin c → Bool} (hfree : ¬ RectHasAllOnes 4 M)
    {A : Finset (Fin r)} (hA : A.card = 3)
    {S : Finset (Fin c)} (hS : ∀ j ∈ S, ∀ i ∈ A, M i j = true)
    (hdeg : ∀ j ∈ S, delta ≤ colDeg M j) :
    S.card * (delta - 3) ≤ 3 * (r - 3) := by
  let R' := Finset.univ \ A
  have hR'card : R'.card = r - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA]
  have hcol : ∀ j ∈ S, delta - 3 ≤ (R'.filter fun i => M i j = true).card := by
    intro j hj
    have hd := hdeg j hj
    have hsplit : colDeg M j =
        (A.filter fun i => M i j = true).card + (R'.filter fun i => M i j = true).card := by
      unfold colDeg
      have hunion : Finset.univ = A ∪ R' := (Finset.union_sdiff_of_subset (Finset.subset_univ A)).symm
      have hdisj : Disjoint A R' := Finset.disjoint_sdiff
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj)]
    have hAones : (A.filter fun i => M i j = true).card = 3 := by
      rw [Finset.filter_true_of_mem fun i hi => hS j hj i hi, hA]
    omega
  have hrow : ∀ i ∈ R', (S.filter fun j => M i j = true).card ≤ 3 := by
    intro i hi
    have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
    have hcard4 : (insert i A).card = 4 := by rw [Finset.card_insert_of_notMem hiA, hA]
    have h4 := common4_le_three hfree hcard4
    have hsub : S.filter (fun j => M i j = true) ⊆
        Finset.univ.filter (fun j => ∀ a ∈ insert i A, M a j = true) := by
      intro j hj
      obtain ⟨hjS, hMij⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact hMij
      · exact hS j hjS a haA
    exact Nat.le_trans (Finset.card_le_card hsub) h4
  have hlo : S.card * (delta - 3) ≤ ∑ j ∈ S, (R'.filter fun i => M i j = true).card := by
    calc S.card * (delta - 3)
        = ∑ _j ∈ S, (delta - 3) := (sum_const_nat S (delta - 3)).symm
      _ ≤ ∑ j ∈ S, (R'.filter fun i => M i j = true).card := sum_le_sum_nat hcol
  have hhi : ∑ i ∈ R', (S.filter fun j => M i j = true).card ≤ 3 * (r - 3) := by
    calc ∑ i ∈ R', (S.filter fun j => M i j = true).card
        ≤ ∑ _i ∈ R', 3 := sum_le_sum_nat hrow
      _ = R'.card * 3 := sum_const_nat R' 3
      _ = 3 * (r - 3) := by rw [hR'card, Nat.mul_comm]
  have hswap : ∑ j ∈ S, (R'.filter fun i => M i j = true).card =
      ∑ i ∈ R', (S.filter fun j => M i j = true).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  omega

/-- Any 3 distinct rows with degree sum `S_deg` share at least `S_deg - 2 * c` columns. -/
theorem common3_card_ge {r c : ℕ} (M : Fin r → Fin c → Bool)
    {A : Finset (Fin r)} (hA : A.card = 3) :
    (∑ i ∈ A, rowDeg M i) ≤ 2 * c + (Finset.univ.filter fun j : Fin c => ∀ i ∈ A, M i j = true).card := by
  let S : Finset (Fin c) := Finset.univ.filter fun j => ∀ i ∈ A, M i j = true
  have hsum_eq : ∑ i ∈ A, rowDeg M i = ∑ j : Fin c, (A.filter fun i => M i j = true).card := by
    simp_rw [rowDeg_eq_sum, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsum_eq]
  have hpt : ∀ j : Fin c,
      (A.filter fun i => M i j = true).card ≤ 2 + (if j ∈ S then 1 else 0) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      have := Finset.card_filter_le A (fun i => M i j = true)
      omega
    · simp only [hj, ↓reduceIte, Nat.add_zero]
      have hex : ∃ i0 ∈ A, M i0 j ≠ true := by
        by_contra hall
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i hi => by
          by_contra hne; exact hall ⟨i, hi, hne⟩⟩)
      obtain ⟨i0, hi0, hfalse⟩ := hex
      have hss : A.filter (fun i => M i j = true) ⊆ A.erase i0 := by
        intro i hi
        have ⟨hiA, hM⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact hfalse hM, hiA⟩
      have hle := Finset.card_le_card hss
      rw [Finset.card_erase_of_mem hi0, hA] at hle
      exact hle
  have htot := sum_le_sum_nat fun j (_ : j ∈ Finset.univ) => hpt j
  rw [Finset.sum_add_distrib, sum_const_nat, Finset.card_univ, Fintype.card_fin,
    ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at htot
  change _ ≤ 2 * c + S.card
  omega

/-- Number of ordered distinct pairs in a Finset `X`. -/
private theorem ordered_pairs_card {α : Type*} [DecidableEq α] (X : Finset α) :
    (∑ u ∈ X, (X.erase u).card) = X.card * (X.card - 1) := by
  have h : ∀ u ∈ X, (X.erase u).card = X.card - 1 := fun u hu => Finset.card_erase_of_mem hu
  rw [Finset.sum_congr rfl h, sum_const_nat]

/-- Two-row common columns bound by double-counting ordered distinct pairs of remaining rows:
if `r1 != r2` and every column has degree `>= delta`, then
`k * ((delta - 2) * (delta - 3)) <= 3 * ((r - 2) * (r - 3))`. -/
theorem common2_bound {r c delta : ℕ} {M : Fin r → Fin c → Bool} (hfree : ¬ RectHasAllOnes 4 M)
    {r1 r2 : Fin r} (hne : r1 ≠ r2)
    (hdeg : ∀ j : Fin c, delta ≤ colDeg M j) :
    let S := Finset.univ.filter fun j : Fin c => M r1 j = true ∧ M r2 j = true
    S.card * ((delta - 2) * (delta - 3)) ≤ 3 * ((r - 2) * (r - 3)) := by
  intro S
  let R' : Finset (Fin r) := (Finset.univ.erase r1).erase r2
  have hR'card : R'.card = r - 2 := by
    have hr2 : r2 ∈ Finset.univ.erase r1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩
    rw [Finset.card_erase_of_mem hr2, Finset.card_erase_of_mem (Finset.mem_univ r1),
      Finset.card_univ, Fintype.card_fin]
    omega
  let f : Fin c → Fin r → Fin r → ℕ :=
    fun j u v => if M u j = true ∧ M v j = true then 1 else 0
  have hlo : S.card * ((delta - 2) * (delta - 3)) ≤
      ∑ j ∈ S, ∑ u ∈ R', ∑ v ∈ R'.erase u, f j u v := by
    calc S.card * ((delta - 2) * (delta - 3))
        = ∑ _j ∈ S, (delta - 2) * (delta - 3) := (sum_const_nat S _).symm
      _ ≤ ∑ j ∈ S, ∑ u ∈ R', ∑ v ∈ R'.erase u, f j u v := by
          apply sum_le_sum_nat
          intro j hj
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          let X := R'.filter fun u => M u j = true
          have hXcard : delta - 2 ≤ X.card := by
            have hd := hdeg j
            have hcol_split : colDeg M j =
                (if M r1 j = true then 1 else 0) + (if M r2 j = true then 1 else 0) + X.card := by
              unfold colDeg
              have h1e : Finset.univ = insert r1 (Finset.univ.erase r1) :=
                (Finset.insert_erase (Finset.mem_univ r1)).symm
              have h2m : r2 ∈ Finset.univ.erase r1 :=
                Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩
              have h2e : Finset.univ.erase r1 = insert r2 R' :=
                (Finset.insert_erase h2m).symm
              rw [h1e, Finset.filter_insert]
              have hr1_n : r1 ∉ Finset.univ.erase r1 := Finset.notMem_erase _ _
              have hr2_n : r2 ∉ R' := Finset.notMem_erase _ _
              rw [h2e] at hr1_n ⊢
              rw [Finset.filter_insert]
              simp only [h1, h2, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (by
                intro hm
                rcases Finset.mem_insert.mp hm with h12 | h1R
                · exact hne h12
                · exact hr1_n (Finset.mem_insert_of_mem (Finset.mem_filter.mp h1R).1))]
              rw [Finset.card_insert_of_notMem (by
                intro hm; exact hr2_n (Finset.mem_filter.mp hm).1)]
              change X.card + 1 + 1 = 1 + 1 + X.card
              omega
            simp only [h1, h2, ↓reduceIte] at hcol_split
            omega
          have hsum_X : ∑ u ∈ R', ∑ v ∈ R'.erase u, f j u v = X.card * (X.card - 1) := by
            rw [← ordered_pairs_card X]
            have hstep1 : ∑ u ∈ R', ∑ v ∈ R'.erase u, f j u v =
                ∑ u ∈ R', if M u j = true then (X.erase u).card else 0 := by
              apply Finset.sum_congr rfl
              intro u _
              by_cases hu : M u j = true
              · simp only [hu, ↓reduceIte]
                have hf_eq : ∀ v ∈ R'.erase u, f j u v = if M v j = true then 1 else 0 := by
                  intro v _; simp [f, hu]
                rw [Finset.sum_congr rfl hf_eq, ← Finset.card_filter]
                congr 1
                ext v
                simp only [X, Finset.mem_filter, Finset.mem_erase]
                tauto
              · simp only [hu]
                exact Finset.sum_eq_zero fun v _ => by simp [f, hu]
            rw [hstep1, ← Finset.sum_filter]
          rw [hsum_X]
          exact Nat.mul_le_mul hXcard (Nat.sub_le_sub_right hXcard 1)
  have hswap : (∑ j ∈ S, ∑ u ∈ R', ∑ v ∈ R'.erase u, f j u v) =
      ∑ u ∈ R', ∑ v ∈ R'.erase u, ∑ j ∈ S, f j u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    exact Finset.sum_comm
  have hhi : (∑ u ∈ R', ∑ v ∈ R'.erase u, ∑ j ∈ S, f j u v) ≤ 3 * ((r - 2) * (r - 3)) := by
    have hinner : ∀ u ∈ R', ∀ v ∈ R'.erase u, ∑ j ∈ S, f j u v ≤ 3 := by
      intro u hu v hv
      have hu1 : u ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have hu2 : u ≠ r2 := (Finset.mem_erase.mp hu).1
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvR' : v ∈ R' := (Finset.mem_erase.mp hv).2
      have hv1 : v ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR').2).1
      have hv2 : v ≠ r2 := (Finset.mem_erase.mp hvR').1
      let A : Finset (Fin r) := {r1, r2, u, v}
      have hA : A.card = 4 := by
        simp [A, hne, hu1.symm, hu2.symm, hv1.symm, hv2.symm, hvu.symm]
      have h4 := common4_le_three hfree hA
      have hle : (∑ j ∈ S, f j u v) = (S.filter fun j => M u j = true ∧ M v j = true).card := by
        rw [Finset.card_filter]
      rw [hle]
      apply Nat.le_trans (Finset.card_le_card _) h4
      intro j hj
      obtain ⟨hjS, hMuj, hMvj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hMr1, hMr2⟩ := (Finset.mem_filter.mp hjS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun a ha => ?_⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    calc ∑ u ∈ R', ∑ v ∈ R'.erase u, ∑ j ∈ S, f j u v
        ≤ ∑ u ∈ R', ∑ _v ∈ R'.erase u, 3 :=
          sum_le_sum_nat fun u hu => sum_le_sum_nat fun v hv => hinner u hu v hv
      _ = ∑ u ∈ R', (R'.erase u).card * 3 := by
          apply Finset.sum_congr rfl; intro u _; exact sum_const_nat _ 3
      _ = (∑ u ∈ R', (R'.erase u).card) * 3 := (sum_mul_nat R' _ 3).symm
      _ = R'.card * (R'.card - 1) * 3 := by rw [ordered_pairs_card]
      _ = 3 * ((r - 2) * (r - 3)) := by
          rw [hR'card, Nat.mul_comm]
          have : r - 2 - 1 = r - 3 := by omega
          rw [this]
  omega

/-- Exact identity `2 * choose m 2 = m * (m - 1)`. -/
theorem mul2_choose2 (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add]
      change 2 * (j + 1) + 2 * Nat.choose (j + 1) 2 = (j + 2) * (j + 1)
      change 2 * Nat.choose (j + 1) 2 = (j + 1) * j at ih
      rw [ih]
      have halg : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
        rw [Nat.add_mul, Nat.mul_comm (j + 1) j]
      omega

/-- Exact identity `6 * choose m 3 = m * (m - 1) * (m - 2)`. -/
theorem mul6_choose3 (m : ℕ) : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ j =>
        rw [Nat.choose_succ_succ, Nat.mul_add]
        have h2 := mul2_choose2 (j + 2)
        change 6 * Nat.choose (j + 2) 2 + 6 * Nat.choose (j + 2) 3 = (j + 3) * (j + 2) * (j + 1)
        change 6 * Nat.choose (j + 2) 3 = (j + 2) * (j + 1) * j at ih
        change 2 * Nat.choose (j + 2) 2 = (j + 2) * (j + 1) at h2
        have h62 : 6 * Nat.choose (j + 2) 2 = 3 * ((j + 2) * (j + 1)) := by omega
        rw [h62, ih]
        have halg : (j + 3) * (j + 2) * (j + 1) = (j + 2) * (j + 1) * j + 3 * ((j + 2) * (j + 1)) := by
          rw [Nat.mul_assoc (j + 3), Nat.add_mul j 3 ((j + 2) * (j + 1)),
            Nat.mul_comm j ((j + 2) * (j + 1))]
        omega

/-- Exact identity `24 * choose m 4 = m * (m - 1) * (m - 2) * (m - 3)`. -/
theorem mul24_choose4 (m : ℕ) :
    24 * Nat.choose m 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  induction m with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ j =>
          rw [Nat.choose_succ_succ, Nat.mul_add]
          have h3 := mul6_choose3 (j + 3)
          change 24 * Nat.choose (j + 3) 3 + 24 * Nat.choose (j + 3) 4 =
            (j + 4) * (j + 3) * (j + 2) * (j + 1)
          change 24 * Nat.choose (j + 3) 4 = (j + 3) * (j + 2) * (j + 1) * j at ih
          change 6 * Nat.choose (j + 3) 3 = (j + 3) * (j + 2) * (j + 1) at h3
          have h243 : 24 * Nat.choose (j + 3) 3 = 4 * ((j + 3) * (j + 2) * (j + 1)) := by omega
          rw [h243, ih]
          have halg : (j + 4) * (j + 3) * (j + 2) * (j + 1) =
              (j + 3) * (j + 2) * (j + 1) * j + 4 * ((j + 3) * (j + 2) * (j + 1)) := by
            have h1 : (j + 4) * (j + 3) * (j + 2) * (j + 1) =
                (j + 4) * ((j + 3) * (j + 2) * (j + 1)) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
            rw [h1, Nat.add_mul, Nat.mul_comm j _]
          omega

/-- Ordered 4-tuples of pairwise distinct elements in a Finset `X`. -/
private theorem ordered_quads_card {α : Type*} [DecidableEq α] (X : Finset α) :
    (∑ a ∈ X, ∑ b ∈ X.erase a, ∑ c ∈ (X.erase a).erase b, (((X.erase a).erase b).erase c).card) =
      X.card * (X.card - 1) * (X.card - 2) * (X.card - 3) := by
  have h1 : ∀ a ∈ X, ∀ b ∈ X.erase a, ∀ c ∈ (X.erase a).erase b,
      (((X.erase a).erase b).erase c).card = X.card - 3 := by
    intro a ha b hb c hc
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    omega
  have h2 : ∀ a ∈ X, ∀ b ∈ X.erase a,
      (∑ c ∈ (X.erase a).erase b, (((X.erase a).erase b).erase c).card) =
        (X.card - 2) * (X.card - 3) := by
    intro a ha b hb
    rw [Finset.sum_congr rfl (h1 a ha b hb), sum_const_nat,
      Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
      show X.card - 1 - 1 = X.card - 2 by omega]
  have h3 : ∀ a ∈ X,
      (∑ b ∈ X.erase a, ∑ c ∈ (X.erase a).erase b, (((X.erase a).erase b).erase c).card) =
        (X.card - 1) * ((X.card - 2) * (X.card - 3)) := by
    intro a ha
    rw [Finset.sum_congr rfl (h2 a ha), sum_const_nat, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl h3, sum_const_nat]
  ac_rfl

/-- Quadruple incidence bound for any subset `H` of rows:
`∑ j, choose (y j) 4 <= 3 * choose H.card 4`, where `y j = #{i ∈ H : M i j = true}`. -/
theorem quad_incidence_bound {r c : ℕ} {M : Fin r → Fin c → Bool} (hfree : ¬ RectHasAllOnes 4 M)
    (H : Finset (Fin r)) :
    (∑ j : Fin c, Nat.choose (H.filter fun i => M i j = true).card 4) ≤ 3 * Nat.choose H.card 4 := by
  suffices h24 : 24 * (∑ j : Fin c, Nat.choose (H.filter fun i => M i j = true).card 4) ≤
      24 * (3 * Nat.choose H.card 4) by omega
  rw [mul_sum_nat]
  simp_rw [mul24_choose4]
  have hrhs : 24 * (3 * Nat.choose H.card 4) =
      3 * (H.card * (H.card - 1) * (H.card - 2) * (H.card - 3)) := by
    rw [← mul24_choose4 H.card, Nat.mul_left_comm]
  rw [hrhs]
  let g : Fin c → Fin r → Fin r → Fin r → Fin r → ℕ :=
    fun j a b d e => if M a j = true ∧ M b j = true ∧ M d j = true ∧ M e j = true then 1 else 0
  have hlhs_eq : ∀ j : Fin c,
      let X := H.filter fun i => M i j = true
      X.card * (X.card - 1) * (X.card - 2) * (X.card - 3) =
        ∑ a ∈ H, ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
          ∑ e ∈ ((H.erase a).erase b).erase d, g j a b d e := by
    intro j X
    rw [← ordered_quads_card X]
    have h4 : ∀ a ∈ H, ∀ b ∈ H.erase a, ∀ d ∈ (H.erase a).erase b,
        (∑ e ∈ ((H.erase a).erase b).erase d, g j a b d e) =
          if M a j = true ∧ M b j = true ∧ M d j = true then
            (((X.erase a).erase b).erase d).card
          else 0 := by
      intro a _ b _ d _
      by_cases h3 : M a j = true ∧ M b j = true ∧ M d j = true
      · simp only [h3]
        have hf : ∀ e ∈ ((H.erase a).erase b).erase d,
            g j a b d e = if M e j = true then 1 else 0 := by
          intro e _; simp [g, h3.1, h3.2.1, h3.2.2]
        rw [Finset.sum_congr rfl hf, ← Finset.card_filter]
        congr 1; ext e
        simp only [X, Finset.mem_filter, Finset.mem_erase]
        tauto
      · simp only [h3]
        exact Finset.sum_eq_zero fun e _ => by
          unfold g; simp only [ite_eq_right_iff]
          intro h4'; exact absurd ⟨h4'.1, h4'.2.1, h4'.2.2.1⟩ h3
    have h3s : ∀ a ∈ H, ∀ b ∈ H.erase a,
        (∑ d ∈ (H.erase a).erase b, ∑ e ∈ ((H.erase a).erase b).erase d, g j a b d e) =
          if M a j = true ∧ M b j = true then
            ∑ d ∈ (X.erase a).erase b, (((X.erase a).erase b).erase d).card
          else 0 := by
      intro a ha b hb
      rw [Finset.sum_congr rfl (h4 a ha b hb)]
      by_cases h2 : M a j = true ∧ M b j = true
      · have hstep : ∀ d ∈ (H.erase a).erase b,
            (if M a j = true ∧ M b j = true ∧ M d j = true then (((X.erase a).erase b).erase d).card else 0) =
            if M d j = true then (((X.erase a).erase b).erase d).card else 0 := by
          intro d _; simp [h2.1, h2.2]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        simp only [h2]
        congr 1; ext d; simp only [X, Finset.mem_filter, Finset.mem_erase]; tauto
      · rw [ite_eq_right (fun h => absurd h h2)]
        exact Finset.sum_eq_zero fun d _ => by
          simp only [ite_eq_right_iff]
          intro h3'; exact absurd ⟨h3'.1, h3'.2.1⟩ h2
    have h2s : ∀ a ∈ H,
        (∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
          ∑ e ∈ ((H.erase a).erase b).erase d, g j a b d e) =
          if M a j = true then
            ∑ b ∈ X.erase a, ∑ d ∈ (X.erase a).erase b, (((X.erase a).erase b).erase d).card
          else 0 := by
      intro a ha
      rw [Finset.sum_congr rfl (h3s a ha)]
      by_cases h1 : M a j = true
      · have hstep : ∀ b ∈ H.erase a,
            (if M a j = true ∧ M b j = true then
              ∑ d ∈ (X.erase a).erase b, (((X.erase a).erase b).erase d).card else 0) =
            if M b j = true then
              ∑ d ∈ (X.erase a).erase b, (((X.erase a).erase b).erase d).card else 0 := by
          intro b _; simp [h1]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        simp only [h1, ↓reduceIte]
        congr 1; ext b; simp only [X, Finset.mem_filter, Finset.mem_erase]; tauto
      · rw [ite_eq_right (fun h => absurd h h1)]
        exact Finset.sum_eq_zero fun b _ => by
          simp only [ite_eq_right_iff]
          intro h2'; exact absurd h2'.1 h1
    rw [Finset.sum_congr rfl h2s, ← Finset.sum_filter]
  simp_rw [hlhs_eq]
  rw [Finset.sum_comm]
  have hswap1 : ∀ a ∈ H,
      (∑ j : Fin c, ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
        ∑ e ∈ ((H.erase a).erase b).erase d, g j a b d e) =
      ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
        ∑ e ∈ ((H.erase a).erase b).erase d, ∑ j : Fin c, g j a b d e := by
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hswap1]
  have hinner : ∀ a ∈ H, ∀ b ∈ H.erase a, ∀ d ∈ (H.erase a).erase b,
      ∀ e ∈ ((H.erase a).erase b).erase d, (∑ j : Fin c, g j a b d e) ≤ 3 := by
    intro a _ b hb d hd e he
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hed : e ≠ d := (Finset.mem_erase.mp he).1
    have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).1
    let Q : Finset (Fin r) := {a, b, d, e}
    have hQ : Q.card = 4 := by
      simp [Q, hba.symm, hda.symm, hea.symm, hdb.symm, heb.symm, hed.symm]
    have h4 := common4_le_three hfree hQ
    have heq : (∑ j : Fin c, g j a b d e) =
        (Finset.univ.filter fun j => ∀ i ∈ Q, M i j = true).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      congr 1
      simp [Q]
    rw [heq]
    exact h4
  calc ∑ a ∈ H, ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
        ∑ e ∈ ((H.erase a).erase b).erase d, ∑ j : Fin c, g j a b d e
      ≤ ∑ a ∈ H, ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
          ∑ _e ∈ ((H.erase a).erase b).erase d, 3 :=
        sum_le_sum_nat fun a ha => sum_le_sum_nat fun b hb =>
          sum_le_sum_nat fun d hd => sum_le_sum_nat fun e he => hinner a ha b hb d hd e he
    _ = 3 * (∑ a ∈ H, ∑ b ∈ H.erase a, ∑ d ∈ (H.erase a).erase b,
          (((H.erase a).erase b).erase d).card) := by
        simp_rw [sum_const_nat, mul_sum_nat]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro d _
        exact Nat.mul_comm _ _
    _ = 3 * (H.card * (H.card - 1) * (H.card - 2) * (H.card - 3)) := by rw [ordered_quads_card]

end Zarankiewicz1617.Basic
