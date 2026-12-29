import Zarankiewicz1617.Basic
import Zarankiewicz1617.BitTables
import Zarankiewicz1617.Complete

/-!
General 11-column canonical projection engine and soundness proofs.
Handles both Case 16 (`n = 16, delta = 10, load >= 100, target = 164`) and
Case 17 (`n = 17, delta = 9, load >= 106, target = 182`) with one shared
kernel-checked engine.
-/

namespace Zarankiewicz1617.Projection

open Zarankiewicz1617.Basic
open Zarankiewicz1617.Lookup
open Zarankiewicz1617.BitTables
open Zarankiewicz1617.Complete

/-- Configuration for an 11-column marked projection search. -/
structure Cfg where
  R         : Nat  -- number of residual rows (n - 1)
  maxZ      : Nat  -- max zeros per residual row and per marked column (n - delta)
  pairMinZ  : Nat  -- min zeros in bitwise OR of two distinct residual rows (11 - pairMaxOnes)
  maxTotalZ : Nat  -- max total zeros across R residual rows (11 * R - minLoad)

def cfg16 : Cfg := { R := 15, maxZ := 6, pairMinZ := 6, maxTotalZ := 65 }
def cfg17 : Cfg := { R := 16, maxZ := 8, pairMinZ := 4, maxTotalZ := 70 }

/-- Canonical row key `(pc11 x, x)` packed as a single natural number. -/
def rowKey (x : Nat) : Nat := pc11 x * 2048 + x

theorem rowKey_mono {x y : Nat} (hx : x < 2048) (hy : y < 2048) (h : rowKey x ≤ rowKey y) :
    pc11 x ≤ pc11 y := by
  unfold rowKey at h
  omega

/-- Apply column permutation `cols` (a list of 11 column indices) to 11-bit mask `m`.
Bit `pos` of `remask m cols` is bit `cols[pos]` of `m`. -/
def remask (m : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (1 &&& (m >>> j)) + 2 * remask m js

theorem one_and_shiftRight (m j : Nat) :
    1 &&& (m >>> j) = if m.testBit j then 1 else 0 := by
  simp only [Nat.testBit, Nat.one_and_eq_mod_two, bne_iff_ne]
  have h := Nat.mod_lt (m >>> j) (by decide : 0 < 2)
  split <;> omega

theorem remask_lt (m : Nat) (cols : List Nat) : remask m cols < 2 ^ cols.length := by
  induction cols with
  | nil => simp [remask]
  | cons j js ih =>
    simp only [remask, List.length_cons, Nat.pow_succ, one_and_shiftRight]
    split <;> omega

theorem remask_testBit (m : Nat) (cols : List Nat) (pos : Nat) :
    (remask m cols).testBit pos =
      if h : pos < cols.length then m.testBit (cols[pos]'h) else false := by
  induction cols generalizing pos with
  | nil => simp [remask]
  | cons j js ih =>
    cases pos with
    | zero =>
      simp only [remask, List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      rw [one_and_shiftRight]
      cases hm : m.testBit j <;> simp [Nat.testBit]
    | succ k =>
      simp only [remask, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      rw [one_and_shiftRight]
      have hdiv : ((if m.testBit j then 1 else 0) + 2 * remask m js) / 2 = remask m js := by
        split <;> omega
      rw [Nat.testBit_succ, hdiv, ih k]

theorem remask_range11 (m : Nat) (hm : m < 2048) : remask m (List.range 11) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [remask_testBit]
  by_cases hi : i < 11
  · simp [hi]
  · simp only [List.length_range, hi, dite_false]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 11 ≤ i)))

/-- Lexicographic strict comparison on `List Nat` using `rowKey`. -/
def lexLt : List Nat → List Nat → Prop
  | [], _ => False
  | _, [] => False
  | x :: xs, y :: ys => rowKey x < rowKey y ∨ (rowKey x = rowKey y ∧ lexLt xs ys)

theorem lexLt_trans {a b c : List Nat} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  induction a generalizing b c with
  | nil => exact False.elim hab
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim hab
    | cons y ys =>
      cases c with
      | nil => exact False.elim hbc
      | cons z zs =>
        rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
        · exact Or.inl (Nat.lt_trans h1 h2)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨he1.trans he2, ih h1 h2⟩

theorem lexLt_irrefl (a : List Nat) : ¬ lexLt a a := by
  induction a with
  | nil => exact id
  | cons x xs ih =>
    rintro (h | ⟨_, h⟩)
    · omega
    · exact ih h

theorem lexLt_append_right {p1 p2 t1 t2 : List Nat} (h : lexLt p1 p2) :
    lexLt (p1 ++ t1) (p2 ++ t2) := by
  induction p1 generalizing p2 with
  | nil => exact False.elim h
  | cons x xs ih =>
    cases p2 with
    | nil => exact False.elim h
    | cons y ys =>
      simp only [List.cons_append, lexLt] at h ⊢
      rcases h with hlt | ⟨heq, hrest⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, ih hrest⟩

/-- Row-wise zero count in column `j`. -/
def holes (j : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (1 &&& (x >>> j)) + holes j xs

theorem holes_append (j : Nat) (P T : List Nat) :
    holes j (P ++ T) = holes j P + holes j T := by
  induction P with
  | nil => simp [holes]
  | cons x xs ih => simp [holes, ih, Nat.add_assoc]

theorem holes_le_length (j : Nat) (L : List Nat) : holes j L ≤ L.length := by
  induction L with
  | nil => simp [holes]
  | cons x xs ih =>
    simp only [holes, List.length_cons, one_and_shiftRight]
    split <;> omega

/-- Total zeros in a list of 11-bit row masks. -/
def totalCost : List Nat → Nat
  | [] => 0
  | x :: xs => pc11 x + totalCost xs

theorem totalCost_append (P T : List Nat) :
    totalCost (P ++ T) = totalCost P + totalCost T := by
  induction P with
  | nil => simp [totalCost]
  | cons x xs ih => simp [totalCost, ih, Nat.add_assoc]

/-- Valid encoded residual 11-column zero-mask sequence. -/
structure Valid (cfg : Cfg) (W : List Nat) : Prop where
  len    : W.length = cfg.R
  bd     : ∀ x ∈ W, x < 2048
  wt     : ∀ x ∈ W, pc11 x ≤ cfg.maxZ
  pair   : ∀ x y, [x, y].Sublist W → cfg.pairMinZ ≤ pc11 (x ||| y)
  triple : ∀ x y z, [x, y, z].Sublist W → 8 ≤ pc11 (x ||| y ||| z)
  sum    : totalCost W ≤ cfg.maxTotalZ
  cols   : ∀ j < 11, holes j W ≤ cfg.maxZ

/-- `W` is sorted in nondecreasing `rowKey` order. -/
def Sorted (W : List Nat) : Prop := W.Pairwise fun x y => rowKey x ≤ rowKey y

/-- `W` is lexicographically minimal under all permutations of its rows and 11 columns. -/
def Optimal (W : List Nat) : Prop :=
  ∀ (V Q : List Nat), V.Perm W → Q.Perm (List.range 11) → ¬ lexLt (V.map (fun m => remask m Q)) W

theorem Optimal.prefix {P T : List Nat} (ho : Optimal (P ++ T)) : Optimal P := by
  intro V Q hV hQ hlt
  have hperm : (V ++ T).Perm (P ++ T) := hV.append_right T
  have hlt_full : lexLt ((V ++ T).map (fun m => remask m Q)) (P ++ T) := by
    rw [List.map_append]
    exact lexLt_append_right hlt
  exact ho (V ++ T) Q hperm hQ hlt_full

theorem optimal_sorted {W : List Nat} (ho : Optimal W) (hbd : ∀ x ∈ W, x < 2048) : Sorted W := by
  unfold Sorted
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  by_contra hgt
  have hlt_ij : rowKey (W[j]'hj) < rowKey (W[i]'hi) := by omega
  let A := W.take i
  let B := (W.drop (i + 1)).take (j - i - 1)
  let C := W.drop (j + 1)
  have hW : W = A ++ (W[i]'hi) :: (B ++ (W[j]'hj) :: C) := by
    have h1 : W = W.take i ++ W.drop i := (List.take_append_drop i W).symm
    have h2 : W.drop i = (W[i]'hi) :: W.drop (i + 1) := List.drop_eq_getElem_cons hi
    have h3 : W.drop (i + 1) = B ++ (W.drop (i + 1)).drop (j - i - 1) :=
      (List.take_append_drop _ _).symm
    have h4 : (W.drop (i + 1)).drop (j - i - 1) = W.drop j := by
      rw [List.drop_drop]; congr 1; omega
    have h5 : W.drop j = (W[j]'hj) :: C := List.drop_eq_getElem_cons hj
    have h34 : W.drop (i + 1) = B ++ W.drop j := by rw [← h4]; exact h3
    calc W = A ++ W.drop i := h1
      _ = A ++ (W[i]'hi) :: W.drop (i + 1) := by rw [h2]
      _ = A ++ (W[i]'hi) :: (B ++ W.drop j) := by rw [h34]
      _ = A ++ (W[i]'hi) :: (B ++ (W[j]'hj) :: C) := by rw [h5]
  let Wswap := A ++ (W[j]'hj) :: (B ++ (W[i]'hi) :: C)
  have hperm_swap : Wswap.Perm W := by
    rw [hW]
    apply List.Perm.append_left A
    exact ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)).trans
      (List.Perm.cons _ List.perm_middle.symm)
  have hlt_swap : lexLt Wswap W := by
    rw [hW]
    have hpref : ∀ L X Y : List Nat, lexLt X Y → lexLt (L ++ X) (L ++ Y) := by
      intro L X Y hXY
      induction L with
      | nil => exact hXY
      | cons a as ih => exact Or.inr ⟨rfl, ih⟩
    exact hpref A _ _ (Or.inl hlt_ij)
  have hmap : Wswap.map (fun m => remask m (List.range 11)) = Wswap :=
    (List.map_congr_left fun m hm => remask_range11 m (hbd m (hperm_swap.subset hm))).trans
      (List.map_id Wswap)
  have hno := ho Wswap (List.range 11) hperm_swap (List.Perm.refl _)
  rw [hmap] at hno
  exact hno hlt_swap

/-- Popcount invariance under column permutation `Q.Perm (List.range 11)`. -/
theorem pc11_remask {m : Nat} {Q : List Nat} (hQ : Q.Perm (List.range 11)) :
    pc11 (remask m Q) = pc11 m := by
  have hpc_eq : ∀ k x, pcK k x = ((List.range k).map (fun i => if x.testBit i then 1 else 0)).sum := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pcK, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih]
  unfold pc11
  rw [hpc_eq 11 (remask m Q), hpc_eq 11 m]
  have hQlen : Q.length = 11 := hQ.length_eq.trans List.length_range
  have hmap_eq : (List.range 11).map (fun i => if (remask m Q).testBit i then 1 else 0) =
      Q.map (fun j => if m.testBit j then 1 else 0) := by
    apply List.ext_getElem (by simp [hQlen])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [remask_testBit, dif_pos (by simp at hi1; omega)]
  rw [hmap_eq]
  exact (hQ.map (fun j => if m.testBit j then 1 else 0)).sum_eq

/-- Fast symmetry cut verifier matching `tools/gen_certs.cpp`. -/
def bitsOf : List Nat → Nat
  | [] => 0
  | j :: js => (1 <<< j) ||| bitsOf js

def distinctLt (d seen : Nat) : List Nat → Bool
  | [] => true
  | r :: rs => decide (r < d) && !(seen.testBit r) && distinctLt d (seen ||| (1 <<< r)) rs

def cmpCut (P cols : List Nat) : List Nat → List Nat → Bool
  | r :: rs, orig :: rest =>
    let src := P.getD r 0
    let wSrc := nibblePC11 src
    let wOrig := nibblePC11 orig
    if wSrc < wOrig then true
    else if wOrig < wSrc then false
    else
      let img := remask src cols
      if img < orig then true
      else if img == orig then cmpCut P cols rs rest
      else false
  | _, _ => false

def checkCut (P rows cols : List Nat) : Bool :=
  (cols.length == 11) && cols.all (fun j => decide (j < 11)) && (bitsOf cols == 2047) &&
  distinctLt P.length 0 rows && cmpCut P cols rows P

private theorem bitsOf_testBit (cols : List Nat) (j : Nat) :
    (bitsOf cols).testBit j = true → j ∈ cols := by
  induction cols with
  | nil => simp [bitsOf]
  | cons c cs ih =>
    intro h
    rw [bitsOf, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
      subst h1; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

theorem perm_range11_of_bits {cols : List Nat}
    (hlen : cols.length = 11) (hlt : ∀ j ∈ cols, j < 11) (hbits : bitsOf cols = 2047) :
    cols.Perm (List.range 11) := by
  have hmem : ∀ j ∈ List.range 11, j ∈ cols := by
    intro j hj
    rw [List.mem_range] at hj
    apply bitsOf_testBit
    rw [hbits]
    have h2047 : (2047 : Nat) = 2 ^ 11 - 1 := by decide
    rw [h2047, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hsub : List.range 11 ⊆ cols := hmem
  have hnd_range : (List.range 11).Nodup := List.nodup_range
  -- If a nodup list of length 11 is a subset of cols (length 11), they are permutations!
  have hnd_cols : cols.Nodup := by
    -- cols.toFinset has card >= (List.range 11).toFinset.card = 11 = cols.length
    have hle : (List.range 11).toFinset.card ≤ cols.toFinset.card :=
      Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    have hr : (List.range 11).toFinset.card = 11 := by
      rw [List.toFinset_card_of_nodup hnd_range, List.length_range]
    have hc : cols.toFinset.card ≤ cols.length := List.toFinset_card_le cols
    have heq : cols.toFinset.card = cols.length := by omega
    have hnd_of_eq : ∀ (L : List Nat), L.toFinset.card = L.length → L.Nodup := by
      intro L
      induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hl
        by_cases ham : a ∈ as
        · have hsub' : (a :: as).toFinset = as.toFinset := by
            ext x; simp only [List.mem_toFinset, List.mem_cons]
            exact ⟨fun h => h.elim (fun e => e ▸ ham) id, Or.inr⟩
          have hle' := List.toFinset_card_le as
          rw [hsub', List.length_cons] at hl
          omega
        · have hins : (a :: as).toFinset.card = as.toFinset.card + 1 := by
            rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simp [ham])]
          rw [hins, List.length_cons] at hl
          exact List.nodup_cons.mpr ⟨ham, ih (by omega)⟩
    exact hnd_of_eq cols heq
  exact (List.perm_ext_iff_of_nodup hnd_cols hnd_range).mpr fun x =>
    ⟨fun hx => List.mem_range.mpr (hlt x hx), fun hx => hmem x hx⟩

private theorem distinctLt_sound {d seen : Nat} {rows : List Nat}
    (h : distinctLt d seen rows = true) :
    rows.Nodup ∧ (∀ r ∈ rows, r < d ∧ seen.testBit r = false) := by
  induction rows generalizing seen with
  | nil => simp
  | cons r rs ih =>
    simp only [distinctLt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hr, hseen⟩, hrest⟩ := h
    obtain ⟨hnd, hmem⟩ := ih hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hrm => ?_, hnd⟩, fun x hx => ?_⟩
    · have hbad := (hmem r hrm).2
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
        decide_eq_true rfl, Bool.or_true] at hbad
      contradiction
    · rcases List.mem_cons.mp hx with rfl | hxm
      · exact ⟨hr, hseen⟩
      · have ⟨hx1, hx2⟩ := hmem x hxm
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hx2
        exact ⟨hx1, hx2.1⟩

private theorem extend_nodup_indices {d : Nat} {rows : List Nat}
    (hnd : rows.Nodup) (hlt : ∀ r ∈ rows, r < d) :
    ∃ tail : List Nat, (rows ++ tail).Perm (List.range d) := by
  let tail := (List.range d).filter (fun x => decide (x ∉ rows))
  refine ⟨tail, ?_⟩
  have hnd_tail : tail.Nodup := List.Nodup.filter _ List.nodup_range
  have hdisj : ∀ a ∈ rows, ∀ b ∈ tail, a ≠ b := by
    intro a ha b hb hab
    subst hab
    have := (List.mem_filter.mp hb).2
    simp [ha] at this
  have hnd_all : (rows ++ tail).Nodup := List.nodup_append.mpr ⟨hnd, hnd_tail, hdisj⟩
  exact (List.perm_ext_iff_of_nodup hnd_all List.nodup_range).mpr fun x => by
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.mem_range.mpr (hlt x hx1)
      · exact (List.mem_filter.mp hx2).1
    · intro hx
      by_cases hxr : x ∈ rows
      · exact List.mem_append_left tail hxr
      · exact List.mem_append_right rows (List.mem_filter.mpr ⟨hx, decide_eq_true hxr⟩)

private theorem cmpCut_lexLt {P cols : List Nat} (hbd : ∀ x ∈ P, x < 2048)
    (hQ : cols.Perm (List.range 11)) {rows tail : List Nat}
    (hlt_r : ∀ r ∈ rows, r < P.length)
    (hcmp : cmpCut P cols rows P = true) :
    lexLt ((rows.map (fun r => remask (P.getD r 0) cols)) ++ tail) P := by
  suffices hgen : ∀ (R Q_orig : List Nat),
      (∀ r ∈ R, r < P.length) → (∀ y ∈ Q_orig, y < 2048) →
      cmpCut P cols R Q_orig = true →
      lexLt ((R.map (fun r => remask (P.getD r 0) cols)) ++ tail) Q_orig from
    hgen rows P hlt_r hbd hcmp
  intro R
  induction R with
  | nil => intro Q_orig _ _ hc; cases Q_orig <;> simp [cmpCut] at hc
  | cons r rs ih =>
    intro Q_orig hR hQbd hc
    cases Q_orig with
    | nil => simp [cmpCut] at hc
    | cons orig rest =>
      simp only [List.map_cons, List.cons_append, lexLt]
      have hrP : r < P.length := hR r List.mem_cons_self
      have hsrc_mem : P.getD r 0 ∈ P := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrP]
        exact List.getElem_mem hrP
      have hsrc_bd : P.getD r 0 < 2048 := hbd _ hsrc_mem
      have horig_bd : orig < 2048 := hQbd orig List.mem_cons_self
      have himg_bd : remask (P.getD r 0) cols < 2048 := by
        have := remask_lt (P.getD r 0) cols
        rw [hQ.length_eq, List.length_range] at this
        exact this
      have hpc_img : pc11 (remask (P.getD r 0) cols) = pc11 (P.getD r 0) := pc11_remask hQ
      unfold cmpCut at hc
      dsimp only at hc
      rw [nibblePC11_eq _ hsrc_bd, nibblePC11_eq _ horig_bd] at hc
      by_cases h1 : pc11 (P.getD r 0) < pc11 orig
      · left; unfold rowKey; rw [hpc_img]; omega
      · simp only [h1, ↓reduceIte] at hc
        by_cases h2 : pc11 orig < pc11 (P.getD r 0)
        · simp only [h2, ↓reduceIte] at hc; contradiction
        · simp only [h2, ↓reduceIte] at hc
          have hpc_eq : pc11 (P.getD r 0) = pc11 orig := by omega
          by_cases h3 : remask (P.getD r 0) cols < orig
          · left; unfold rowKey; rw [hpc_img, hpc_eq]; omega
          · simp only [h3, ↓reduceIte] at hc
            by_cases h4 : (remask (P.getD r 0) cols == orig) = true
            · simp only [h4, ↓reduceIte] at hc
              have heq_m := beq_iff_eq.mp h4
              right
              refine ⟨by unfold rowKey; rw [hpc_img, hpc_eq, heq_m], ?_⟩
              exact ih rest (fun x hx => hR x (List.mem_cons_of_mem _ hx))
                (fun y hy => hQbd y (List.mem_cons_of_mem _ hy)) hc
            · simp only [h4, ↓reduceIte] at hc; contradiction

theorem checkCut_no {P : List Nat} {rows cols : List Nat}
    (hopt : Optimal P) (hbd : ∀ x ∈ P, x < 2048) (hok : checkCut P rows cols = true) : False := by
  simp only [checkCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hlen, hclt⟩, hbits⟩, hdist⟩, hcmp⟩ := hok
  have hQ : cols.Perm (List.range 11) := perm_range11_of_bits hlen hclt hbits
  obtain ⟨hnd, hrlt⟩ := distinctLt_sound hdist
  obtain ⟨tailIdx, hpermIdx⟩ := extend_nodup_indices hnd (fun r hr => (hrlt r hr).1)
  let V : List Nat := (rows ++ tailIdx).map (fun r => P.getD r 0)
  have hVperm : V.Perm P := by
    have hrange_map : (List.range P.length).map (fun r => P.getD r 0) = P := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
      rfl
    exact hrange_map ▸ hpermIdx.map (fun r => P.getD r 0)
  have hlt : lexLt (V.map (fun m => remask m cols)) P := by
    simp only [V, List.map_append, List.map_map]
    exact cmpCut_lexLt hbd hQ (fun r hr => (hrlt r hr).1) hcmp
  exact hopt V cols hVperm hQ hlt

/-- Candidate bitmask step and screening functions. -/
def listCost : List Nat → Nat
  | [] => 0
  | x :: xs => nibblePC11 x + listCost xs

theorem listCost_eq {P : List Nat} (hbd : ∀ x ∈ P, x < 2048) : listCost P = totalCost P := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
    rw [listCost, totalCost, nibblePC11_eq x (hbd x List.mem_cons_self),
      ih (fun y hy => hbd y (List.mem_cons_of_mem _ hy))]

def weightLe11 (k : Nat) : Nat :=
  if 11 ≤ k then all2048 else all2048 ^^^ weightGe11Fast (k + 1)

theorem weightLe11_bit (k y : Nat) (hy : y < 2048) :
    (weightLe11 k).testBit y = decide (pc11 y ≤ k) := by
  unfold weightLe11
  by_cases h11 : 11 ≤ k
  · rw [if_pos h11, all2048_bit y hy]
    have := pcK_le 11 y
    symm; exact decide_eq_true (by unfold pc11; omega)
  · rw [if_neg h11, Nat.testBit_xor, all2048_bit y hy, weightGe11Fast_bit (k + 1) y (by omega) hy]
    by_cases hle : pc11 y ≤ k
    · have : ¬ (k + 1 ≤ pc11 y) := by omega
      simp [hle, this]
    · have : k + 1 ≤ pc11 y := by omega
      simp [hle, this]

def startMask (cfg : Cfg) : Nat := weightLe11 cfg.maxZ

theorem startMask_ok {cfg : Cfg} {W : List Nat} (hv : Valid cfg W) :
    ∀ y ∈ W, (startMask cfg).testBit y = true := by
  intro y hy
  rw [startMask, weightLe11_bit cfg.maxZ y (hv.bd y hy)]
  exact decide_eq_true (hv.wt y hy)

def geKeyMask (x : Nat) : Nat :=
  let w := nibblePC11 x
  weightGe11Fast (w + 1) ||| (weightGe11Fast w &&& (all2048 ^^^ ((1 <<< x) - 1)))

theorem geKeyMask_ok {x y : Nat} (hx : x < 2048) (hy : y < 2048) (hord : rowKey x ≤ rowKey y) :
    (geKeyMask x).testBit y = true := by
  unfold geKeyMask
  rw [nibblePC11_eq x hx]
  have hwx : pc11 x ≤ 11 := pcK_le 11 x
  have hwy : pc11 x ≤ pc11 y := rowKey_mono hx hy hord
  rw [Nat.testBit_or, Bool.or_eq_true, weightGe11Fast_bit (pc11 x + 1) y (by omega) hy]
  by_cases hgt : pc11 x + 1 ≤ pc11 y
  · left; exact decide_eq_true hgt
  · right
    have heq : pc11 y = pc11 x := by omega
    have hxy : x ≤ y := by unfold rowKey at hord; omega
    rw [Nat.testBit_and, weightGe11Fast_bit (pc11 x) y (by omega) hy,
      Nat.testBit_xor, all2048_bit y hy, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one]
    have hnot : ¬ (y < x) := by omega
    simp [heq, hnot]

def pairMask (pairMinZ x : Nat) : Nat :=
  if pairMinZ == 6 then lookup6 x else lookup4 x

def tripleMasks (x : Nat) : List Nat → Nat
  | [] => all2048
  | z :: zs => lookup8 (x ||| z) &&& tripleMasks x zs

def step (cfg : Cfg) (P : List Nat) (V x : Nat) : Nat :=
  V &&& pairMask cfg.pairMinZ x &&& geKeyMask x &&& tripleMasks x P

private theorem tripleMasks_ok {x y : Nat} {P : List Nat}
    (hx : x < 2048) (hy : y < 2048) (hP : ∀ z ∈ P, z < 2048)
    (htr : ∀ z ∈ P, 8 ≤ pc11 (z ||| x ||| y)) :
    (tripleMasks x P).testBit y = true := by
  induction P with
  | nil => exact all2048_bit y hy
  | cons z zs ih =>
    have hz : z < 2048 := hP z List.mem_cons_self
    have hxz : x ||| z < 2048 := Nat.or_lt_two_pow (n := 11) hx hz
    rw [tripleMasks, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, ih (fun u hu => hP u (List.mem_cons_of_mem _ hu))
      (fun u hu => htr u (List.mem_cons_of_mem _ hu))⟩
    rw [lookup8_bit (x ||| z) y hxz hy]
    apply decide_eq_true
    have h1 := htr z List.mem_cons_self
    have heq : y ||| (x ||| z) = z ||| x ||| y := by
      rw [Nat.or_comm y (x ||| z), Nat.or_comm x z]
    rw [heq]; exact h1

theorem step_ok {cfg : Cfg} (hpm : cfg.pairMinZ = 6 ∨ cfg.pairMinZ = 4)
    {P T : List Nat} {x V : Nat}
    (hv : Valid cfg (P ++ x :: T)) (hs : Sorted (P ++ x :: T))
    (hprev : ∀ y ∈ x :: T, V.testBit y = true) :
    ∀ y ∈ T, (step cfg P V x).testBit y = true := by
  intro y hy
  have hy_in : y ∈ x :: T := List.mem_cons_of_mem x hy
  have hx : x < 2048 := hv.bd x (List.mem_append_right P List.mem_cons_self)
  have hyb : y < 2048 := hv.bd y (List.mem_append_right P hy_in)
  have hsub2 : [x, y].Sublist (P ++ x :: T) :=
    ((List.singleton_sublist.mpr hy).cons_cons x).trans (List.sublist_append_right P _)
  have hpair := hv.pair x y hsub2
  have hord := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 y hy
  rw [step, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, hprev y hy_in,
    geKeyMask_ok hx hyb hord]
  have hpm_ok : (pairMask cfg.pairMinZ x).testBit y = true := by
    unfold pairMask
    rcases hpm with h6 | h4
    · rw [h6]; simp only [beq_self_eq_true, ite_true]
      rw [lookup6_bit x y hx hyb, Nat.or_comm y x]
      exact decide_eq_true (h6 ▸ hpair)
    · rw [h4]; simp only [show (4 == 6) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [lookup4_bit x y hx hyb, Nat.or_comm y x]
      exact decide_eq_true (h4 ▸ hpair)
  rw [hpm_ok, Bool.true_and, Bool.true_and, Bool.true_and]
  apply tripleMasks_ok hx hyb (fun z hz => hv.bd z (List.mem_append_left _ hz))
  intro z hz
  have hsub3 : [z, x, y].Sublist (P ++ x :: T) :=
    (List.singleton_sublist.mpr hz).append ((List.singleton_sublist.mpr hy).cons_cons x)
  exact hv.triple z x y hsub3

def separated : List Nat → Nat
  | [] => 0
  | x :: xs => (x ^^^ (x >>> 1)) ||| separated xs

theorem separated_false_same {P : List Nat} {j : Nat} (he : (separated P).testBit j = false) :
    ∀ x ∈ P, x.testBit j = x.testBit (j + 1) := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    rw [separated, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.add_comm 1 j, Bool.or_eq_false_iff] at he
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · have h1 := he.1
      cases b1 : y.testBit j <;> cases b2 : y.testBit (j + 1) <;> simp_all
    · exact ih he.2 y hmem

/-- If columns `j` and `j+1` agree on every row in `P`, then in an `Optimal` extension
`P ++ x :: T`, we cannot have `x.testBit j = false` and `x.testBit (j+1) = true`. -/
theorem tied_col_order {P T : List Nat} {x : Nat}
    (ho : Optimal (P ++ x :: T)) (hbd : ∀ m ∈ P ++ x :: T, m < 2048)
    {j : Nat} (hj : j < 10)
    (hsame : ∀ m ∈ P, m.testBit j = m.testBit (j + 1)) :
    x.testBit j = true ∨ x.testBit (j + 1) = false := by
  by_contra hbad
  have h0 : x.testBit j = false := by
    cases hb : x.testBit j with | true => exact absurd (Or.inl hb) hbad | false => rfl
  have h1 : x.testBit (j + 1) = true := by
    cases hb : x.testBit (j + 1) with | false => exact absurd (Or.inr hb) hbad | true => rfl
  -- Swap columns j and j+1 in List.range 11
  let swapIdx (k : Nat) : Nat := if k = j then j + 1 else if k = j + 1 then j else k
  let Q : List Nat := (List.range 11).map swapIdx
  have hQ : Q.Perm (List.range 11) := by
    apply perm_range11_of_bits (by simp [Q])
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hk
      dsimp [swapIdx]; split <;> [omega; split <;> omega]
    · -- Prove bitsOf Q = 2047 by testBit extensionality
      apply Nat.eq_of_testBit_eq
      intro b
      have hbits_iff : ∀ L : List Nat, (bitsOf L).testBit b = decide (b ∈ L) := by
        intro L; induction L with
        | nil => simp [bitsOf]
        | cons a as ihl =>
          rw [bitsOf, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, ihl]
          by_cases hba : a = b
          · subst hba; simp
          · simp [hba, Ne.symm hba]
      rw [hbits_iff]
      have h2047 : (2047 : Nat) = 2 ^ 11 - 1 := by decide
      rw [h2047, Nat.testBit_two_pow_sub_one]
      congr 1
      apply propext
      constructor
      · intro hb
        obtain ⟨k, hk, hke⟩ := List.mem_map.mp hb
        rw [List.mem_range] at hk
        dsimp [swapIdx] at hke; split at hke <;> [omega; split at hke <;> omega]
      · intro hb
        refine List.mem_map.mpr ⟨swapIdx b, List.mem_range.mpr ?_, ?_⟩
        · dsimp [swapIdx]; split <;> [omega; split <;> omega]
        · dsimp [swapIdx]
          by_cases h1 : b = j
          · subst h1; simp
          · by_cases h2 : b = j + 1
            · subst h2; simp
            · simp [h1, h2]
  -- Show remask m Q = m for all m ∈ P
  have hfix : ∀ m ∈ P, remask m Q = m := by
    intro m hm
    have hmbd : m < 2048 := hbd m (List.mem_append_left _ hm)
    apply Nat.eq_of_testBit_eq
    intro b
    rw [remask_testBit]
    by_cases hb : b < 11
    · have hlen : Q.length = 11 := by simp [Q]
      simp only [hlen, hb, ↓reduceDIte]
      have hQb : Q[b]'(by omega) = swapIdx b := by simp [Q]
      rw [hQb]
      dsimp [swapIdx]
      by_cases hbj : b = j
      · subst hbj; simp only [↓reduceIte]; exact (hsame m hm).symm
      · simp only [hbj, ↓reduceIte]
        by_cases hbj1 : b = j + 1
        · subst hbj1; simp only [↓reduceIte]; exact hsame m hm
        · simp only [hbj1, ↓reduceIte]
    · have hlen : Q.length = 11 := by simp [Q]
      simp only [hlen, hb, ↓reduceDIte]
      symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmbd (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 11 ≤ b)))
  -- Show remask x Q < x (strictly smaller at bit j+1 -> j!)
  have hxbd : x < 2048 := hbd x (List.mem_append_right _ List.mem_cons_self)
  have hadd_or : ∀ (k m : Nat), m.testBit k = false → m + 2 ^ k = m ||| 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro m hm
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      have hmod : m % 2 = 0 := by simp [Nat.testBit] at hm; omega
      cases b with
      | zero => simp [Nat.testBit]; omega
      | succ b' =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        simp [hdiv]
    | succ k ih =>
      intro m hm
      have hhalf : (m / 2).testBit k = false := by rw [← Nat.testBit_succ]; exact hm
      have hih := ih (m / 2) hhalf
      apply Nat.eq_of_testBit_eq; intro b
      cases b with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        simp only [Nat.testBit_zero, Nat.pow_succ]
        have : (m + 2 ^ k * 2) % 2 = m % 2 := by omega
        simp [this]
      | succ b' =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          show (m + 2 ^ (k + 1)) / 2 = m / 2 + 2 ^ k by rw [Nat.pow_succ]; omega,
          hih, Nat.testBit_or,
          show 2 ^ (k + 1) / 2 = 2 ^ k by rw [Nat.pow_succ]; omega]
  have hrem_x_lt : remask x Q < x := by
    have hadd : remask x Q + 2 ^ j = x := by
      have hrx_j1 : (remask x Q).testBit (j + 1) = false := by
        rw [remask_testBit, dite_eq_left (by simp [Q]; omega)]
        simp [Q, swapIdx, h0]
      have heq1 : remask x Q + 2 ^ (j + 1) = remask x Q ||| 2 ^ (j + 1) :=
        hadd_or (j + 1) (remask x Q) hrx_j1
      have heq2 : x + 2 ^ j = x ||| 2 ^ j := hadd_or j x h0
      have hor_eq : remask x Q ||| 2 ^ (j + 1) = x ||| 2 ^ j := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, remask_testBit]
        by_cases hb : b < 11
        · have hbl : b < Q.length := by simp [Q]; omega
          simp only [hbl, ↓reduceDIte]
          have hQb : Q[b]'hbl = swapIdx b := by simp [Q]
          rw [hQb]; dsimp [swapIdx]
          by_cases hbj : b = j
          · subst hbj; simp [h1]
          · by_cases hbj1 : b = j + 1
            · subst hbj1; simp [h1]
            · have h1' : ¬ (j + 1 = b) := fun h => hbj1 h.symm
              have h2' : ¬ (j = b) := fun h => hbj h.symm
              simp [hbj, hbj1, h1', h2']
        · have hbl : ¬ (b < Q.length) := by simp [Q]; omega
          simp only [hbl, ↓reduceDIte]
          have hxb : x.testBit b = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxbd (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 11 ≤ b)))
          have h1' : ¬ (j + 1 = b) := by omega
          have h2' : ¬ (j = b) := by omega
          simp [hxb, h1', h2']
      have hsum_eq : remask x Q + 2 ^ (j + 1) = x + 2 ^ j := by rw [heq1, hor_eq, ← heq2]
      rw [Nat.pow_succ, Nat.mul_two] at hsum_eq
      omega
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    omega
  have hlt_full : lexLt ((P ++ x :: T).map (fun m => remask m Q)) (P ++ x :: T) := by
    rw [List.map_append, List.map_cons]
    have hPmap : P.map (fun m => remask m Q) = P :=
      (List.map_congr_left hfix).trans (List.map_id P)
    rw [hPmap]
    have hpref : ∀ L X Y : List Nat, lexLt X Y → lexLt (L ++ X) (L ++ Y) := by
      intro L X Y hXY; induction L with | nil => exact hXY | cons _ _ ih => exact Or.inr ⟨rfl, ih⟩
    apply hpref P
    left
    unfold rowKey
    rw [pc11_remask hQ]
    omega
  exact ho (P ++ x :: T) Q (List.Perm.refl _) hQ hlt_full

def omitPlane11 (j : Nat) : Nat := plane11Fast j ^^^ all2048

theorem omitPlane11_bit (j y : Nat) (hj : j < 11) (hy : y < 2048) :
    (omitPlane11 j).testBit y = !(y.testBit j) := by
  rw [omitPlane11, Nat.testBit_xor, plane11Fast_bit j y hj hy, all2048_bit y hy]
  cases y.testBit j <;> rfl

def budgetScreen (cfg : Cfg) (P : List Nat) (V : Nat) : Nat :=
  let c := listCost P
  if cfg.maxTotalZ < c then 0
  else
    let k := (cfg.maxTotalZ - c) / (cfg.R - P.length)
    if cfg.maxZ ≤ k then V else V &&& weightLe11 k

theorem budgetScreen_ok {cfg : Cfg} {P T : List Nat} {x V : Nat}
    (hv : Valid cfg (P ++ x :: T)) (hs : Sorted (P ++ x :: T))
    (hb : V.testBit x = true) : (budgetScreen cfg P V).testBit x = true := by
  have hPbd : ∀ m ∈ P, m < 2048 := fun m hm => hv.bd m (List.mem_append_left _ hm)
  have hx : x < 2048 := hv.bd x (List.mem_append_right _ List.mem_cons_self)
  have hlen := hv.len
  rw [List.length_append, List.length_cons] at hlen
  have hsum := hv.sum
  rw [totalCost_append] at hsum
  have htail_ge : (T.length + 1) * pc11 x ≤ totalCost (x :: T) := by
    have hge : ∀ y ∈ x :: T, pc11 x ≤ pc11 y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hym
      · exact Nat.le_refl _
      · exact rowKey_mono hx (hv.bd y (List.mem_append_right _ (List.mem_cons_of_mem _ hym)))
          ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 y hym)
    have haux : ∀ L : List Nat, (∀ y ∈ L, pc11 x ≤ pc11 y) → L.length * pc11 x ≤ totalCost L := by
      intro L hL
      induction L with
      | nil => simp [totalCost]
      | cons u us ih =>
        simp only [List.length_cons, Nat.succ_mul, totalCost]
        have h1 := hL u List.mem_cons_self
        have h2 := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
        omega
    simpa [List.length_cons] using haux (x :: T) hge
  unfold budgetScreen
  rw [listCost_eq hPbd]
  have hnotgt : ¬ (cfg.maxTotalZ < totalCost P) := by omega
  simp only [hnotgt, ↓reduceIte]
  split
  · exact hb
  · rw [Nat.testBit_and, hb, Bool.true_and, weightLe11_bit _ x hx]
    apply decide_eq_true
    apply (Nat.le_div_iff_mul_le (by omega : 0 < cfg.R - P.length)).mpr
    have hrem : cfg.R - P.length = T.length + 1 := by omega
    rw [hrem, Nat.mul_comm]
    omega

def screenCols (maxZ : Nat) (P : List Nat) (sep : Nat) : Nat → Nat → Nat
  | 0, V => V
  | j + 1, V =>
    if V == 0 then 0
    else
      let h := holes j P
      let V1 := if maxZ < h then 0 else if h == maxZ then V &&& omitPlane11 j else V
      let V2 := if j < 10 && !(sep.testBit j) then
          V1 &&& (plane11Fast j ||| omitPlane11 (j + 1))
        else V1
      screenCols maxZ P sep j V2

theorem screenCols_ok {cfg : Cfg} {P T : List Nat} {x V : Nat}
    (hv : Valid cfg (P ++ x :: T)) (ho : Optimal (P ++ x :: T))
    (hb : V.testBit x = true) (k : Nat) (hk : k ≤ 11) :
    (screenCols cfg.maxZ P (separated P) k V).testBit x = true := by
  induction k generalizing V with
  | zero => exact hb
  | succ j ih =>
    have hne : (V == 0) = false := by
      apply beq_false_of_ne
      intro heq; rw [heq, Nat.zero_testBit] at hb; contradiction
    rw [screenCols, if_neg (by simp [hne])]
    have hj : j < 11 := by omega
    have hx : x < 2048 := hv.bd x (List.mem_append_right _ List.mem_cons_self)
    have hcol := hv.cols j hj
    rw [holes_append, holes, one_and_shiftRight] at hcol
    have hnotgt : ¬ (cfg.maxZ < holes j P) := by omega
    have hV1 : (if cfg.maxZ < holes j P then 0
        else if holes j P == cfg.maxZ then V &&& omitPlane11 j else V).testBit x = true := by
      rw [if_neg hnotgt]
      by_cases heq : holes j P == cfg.maxZ
      · simp only [heq, ↓reduceIte, Nat.testBit_and, hb, Bool.true_and, omitPlane11_bit j x hj hx]
        have heqn := beq_iff_eq.mp heq
        cases hxj : x.testBit j with
        | false => rfl
        | true => simp only [hxj, ↓reduceIte] at hcol; omega
      · simp only [heq, ↓reduceIte]; exact hb
    apply ih _ (by omega)
    by_cases htie : (j < 10 && !((separated P).testBit j)) = true
    · rw [if_pos htie, Nat.testBit_and, hV1, Bool.true_and, Nat.testBit_or]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htie
      rw [plane11Fast_bit j x hj hx, omitPlane11_bit (j + 1) x (by omega) hx]
      rcases tied_col_order ho hv.bd htie.1 (separated_false_same htie.2) with h1 | h2
      · rw [h1]; rfl
      · rw [h2]; simp
    · rw [if_neg htie]; exact hV1

def screen (cfg : Cfg) (mode : Nat) (P : List Nat) (V : Nat) : Nat :=
  if mode == 0 then V
  else if mode == 1 then budgetScreen cfg P V
  else
    let V1 := budgetScreen cfg P V
    if V1 == 0 then 0 else screenCols cfg.maxZ P (separated P) 11 V1

theorem screen_ok {cfg : Cfg} {P T : List Nat} {x V : Nat} (mode : Nat)
    (hv : Valid cfg (P ++ x :: T)) (ho : Optimal (P ++ x :: T)) (hs : Sorted (P ++ x :: T))
    (hb : V.testBit x = true) : (screen cfg mode P V).testBit x = true := by
  unfold screen
  by_cases h0 : mode == 0
  · rw [if_pos h0]; exact hb
  · rw [if_neg h0]
    by_cases h1 : mode == 1
    · rw [if_pos h1]; exact budgetScreen_ok hv hs hb
    · rw [if_neg h1]
      have hV1 := budgetScreen_ok hv hs hb
      have hne : (budgetScreen cfg P V == 0) = false := by
        apply beq_false_of_ne; intro e; rw [e, Nat.zero_testBit] at hV1; contradiction
      rw [if_neg (by simp [hne])]
      exact screenCols_ok hv ho hV1 11 (Nat.le_refl 11)

/-- Certified search walk tree. -/
inductive Walk where
  | term (idx : Nat)
  | cut  (rows cols : List Nat)
  | link (idx : Nat)
  | node (mode : Nat) (kids : List (Nat × Walk))

def opts : List (Nat × Walk) → Nat
  | [] => 0
  | (x, _) :: ks => (1 <<< x) ||| opts ks

theorem opts_mem {kids : List (Nat × Walk)} {x : Nat} (hb : (opts kids).testBit x = true) :
    ∃ w, (x, w) ∈ kids := by
  induction kids with
  | nil => simp [opts] at hb
  | cons p ks ih =>
    rcases p with ⟨a, w⟩
    rw [opts, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
      subst h1; exact ⟨w, List.mem_cons_self⟩
    · obtain ⟨w', hm⟩ := ih h2; exact ⟨w', List.mem_cons_of_mem _ hm⟩

def checkWalk (cfg : Cfg) (L : Array (List Nat × Nat)) (terms : Array (List Nat))
    (P : List Nat) (V : Nat) : Nat → Walk → Bool
  | 0, _ => false
  | _ + 1, .term i =>
    (P.length == cfg.R) &&
    match terms[i]? with
    | some t => P == t
    | none => false
  | _ + 1, .cut rows cols => checkCut P rows cols
  | _ + 1, .link i =>
    match L[i]? with
    | some (P', V') => (P == P') && (V == V')
    | none => false
  | k + 1, .node mode kids =>
    let A := screen cfg mode P V
    decide (P.length < cfg.R) && ((A &&& opts kids) == A) &&
    kids.all fun (x, child) =>
      match child with
      | .cut rows cols => checkCut (P ++ [x]) rows cols
      | _ => checkWalk cfg L terms (P ++ [x]) (step cfg P V x) k child

def Listed (terms : Array (List Nat)) (W : List Nat) : Prop :=
  ∃ (i : Nat) (hi : i < terms.size), W = terms[i]'hi

def Job (cfg : Cfg) (terms : Array (List Nat)) (P : List Nat) (V : Nat) : Prop :=
  ∀ T, Valid cfg (P ++ T) → Optimal (P ++ T) → Sorted (P ++ T) →
    (∀ x ∈ T, V.testBit x = true) → Listed terms (P ++ T)

def Solved (cfg : Cfg) (terms : Array (List Nat)) (L : Array (List Nat × Nat)) : Prop :=
  ∀ (i : Nat) (hi : i < L.size), Job cfg terms (L[i]'hi).1 (L[i]'hi).2

theorem solved_empty {cfg : Cfg} {terms : Array (List Nat)} : Solved cfg terms #[] := by
  intro i hi; simp at hi

theorem checkWalk_sound {cfg : Cfg} {L : Array (List Nat × Nat)} {terms : Array (List Nat)}
    {P : List Nat} {V n : Nat} {w : Walk}
    (hok : checkWalk cfg L terms P V n w = true) (hL : Solved cfg terms L)
    (hpm : cfg.pairMinZ = 6 ∨ cfg.pairMinZ = 4 := by first | exact Or.inl rfl | exact Or.inr rfl) :
    Job cfg terms P V := by
  induction n generalizing P V w with
  | zero => simp [checkWalk] at hok
  | succ k ih =>
    intro T hv ho hs hprev
    have hlen := hv.len
    rw [List.length_append] at hlen
    cases w with
    | term i =>
      simp only [checkWalk, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hPlen, hmatch⟩ := hok
      have hT : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hT
      rw [List.append_nil]
      cases ht : terms[i]? with
      | none => rw [ht] at hmatch; simp at hmatch
      | some t =>
        rw [ht] at hmatch
        have heq := beq_iff_eq.mp hmatch
        have hi : i < terms.size := by
          by_contra hge
          rw [Array.getElem?_eq_none (by omega)] at ht; contradiction
        rw [Array.getElem?_eq_getElem hi] at ht
        exact ⟨i, hi, heq.trans (Option.some.inj ht).symm⟩
    | cut rows cols =>
      exact False.elim (checkCut_no ho.prefix (fun m hm => hv.bd m (List.mem_append_left T hm)) hok)
    | link i =>
      simp only [checkWalk] at hok
      cases hl : L[i]? with
      | none => rw [hl] at hok; simp at hok
      | some pv =>
        rw [hl] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        have hi : i < L.size := by
          by_contra hge
          rw [Array.getElem?_eq_none (by omega)] at hl; contradiction
        rw [Array.getElem?_eq_getElem hi] at hl
        have hpv := Option.some.inj hl
        have hj := hL i hi
        rw [hpv, ← hok.1, ← hok.2] at hj
        exact hj T hv ho hs hprev
    | node mode kids =>
      simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨hlt, hcov⟩, hkids⟩ := hok
      cases T with
      | nil => simp at hlen; omega
      | cons x X =>
        have hscr := screen_ok mode hv ho hs (hprev x List.mem_cons_self)
        have hbit := congrArg (fun z => z.testBit x) hcov
        rw [Nat.testBit_and, hscr, Bool.true_and] at hbit
        obtain ⟨child, hmem⟩ := opts_mem hbit
        have hck := List.all_eq_true.mp hkids (x, child) hmem
        cases child with
        | cut rows cols =>
          have hv' : Valid cfg ((P ++ [x]) ++ X) := by simpa [List.append_assoc] using hv
          have ho' : Optimal ((P ++ [x]) ++ X) := by simpa [List.append_assoc] using ho
          exact False.elim (checkCut_no ho'.prefix
            (fun m hm => hv'.bd m (List.mem_append_left X hm)) hck)
        | term i =>
          have hnext := ih hck X
          simp only [List.append_assoc, List.singleton_append] at hnext
          exact hnext hv ho hs (step_ok hpm hv hs hprev)
        | link i =>
          have hnext := ih hck X
          simp only [List.append_assoc, List.singleton_append] at hnext
          exact hnext hv ho hs (step_ok hpm hv hs hprev)
        | node m2 k2 =>
          have hnext := ih hck X
          simp only [List.append_assoc, List.singleton_append] at hnext
          exact hnext hv ho hs (step_ok hpm hv hs hprev)

-- =========================================================================
-- Matrix-to-Projection Bridge:
-- Connects any K_{4,4}-free n x n matrix with a pivot row and 11 marked
-- columns of residual load >= minLoad to a Valid + Optimal + Sorted list
-- AND connects a terminal match to HasCompletion (contradicting NoCompletion).
-- =========================================================================

/-- Encode a residual row `r` against 11 columns `C` as an 11-bit zero-mask. -/
def missRow {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) : List (Fin n) → Nat
  | [] => 0
  | c :: cs => (if M r c then 0 else 1) + 2 * missRow M r cs

theorem missRow_lt {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (C : List (Fin n)) :
    missRow M r C < 2 ^ C.length := by
  induction C with
  | nil => simp [missRow]
  | cons c cs ih =>
    simp only [missRow, List.length_cons, Nat.pow_succ]
    cases M r c <;> simp <;> omega

theorem missRow_testBit {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (C : List (Fin n)) (j : Nat) :
    (missRow M r C).testBit j =
      if h : j < C.length then !(M r (C[j]'h)) else false := by
  induction C generalizing j with
  | nil => simp [missRow]
  | cons c cs ih =>
    cases j with
    | zero =>
      simp only [missRow, List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases M r c <;> simp [Nat.testBit] <;> omega
    | succ k =>
      simp only [missRow, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have hdiv : ((if M r c = true then 0 else 1) + 2 * missRow M r cs) / 2 = missRow M r cs := by
        cases M r c <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih k]

/-- Encode residual rows `R` and 11 columns `C`. -/
def encodeRows {n : Nat} (M : Fin n → Fin n → Bool) (R C : List (Fin n)) : List Nat :=
  R.map (fun r => missRow M r C)

theorem remask_missRow {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n) (C : List (Fin n))
    (hClen : C.length = 11) (Q : List Nat) (hQ : Q.Perm (List.range 11)) :
    remask (missRow M r C) Q =
      missRow M r (Q.map fun j => C.getD j ⟨0, by
        cases C with | nil => simp at hClen | cons c _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩) := by
  have hQlen : Q.length = 11 := hQ.length_eq.trans List.length_range
  apply Nat.eq_of_testBit_eq
  intro pos
  rw [remask_testBit, missRow_testBit]
  simp only [List.length_map]
  by_cases hpos : pos < Q.length
  · simp only [hpos, ↓reduceDIte, List.getElem_map]
    have hQj : Q[pos]'hpos < 11 := List.mem_range.mp (hQ.subset (List.getElem_mem hpos))
    have hQjC : Q[pos]'hpos < C.length := by omega
    rw [missRow_testBit]
    simp only [hQjC, ↓reduceDIte]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hQjC]
    rfl
  · simp only [hpos, ↓reduceDIte]

theorem pc11_missRow_add_ones {n : Nat} (M : Fin n → Fin n → Bool) (r : Fin n)
    (C : List (Fin n)) (hClen : C.length = 11) :
    pc11 (missRow M r C) + (C.filter fun c => M r c).length = 11 := by
  have haux : ∀ k, k ≤ C.length →
      pcK k (missRow M r C) + ((C.take k).filter fun c => M r c).length = k := by
    intro k
    induction k with
    | zero => intro _; simp [pcK]
    | succ k ih =>
      intro hk
      have hkC : k < C.length := by omega
      rw [pcK, missRow_testBit]
      simp only [hkC, ↓reduceDIte]
      rw [List.take_succ_eq_append_getElem hkC, List.filter_append, List.length_append,
        List.filter_cons]
      have hih := ih (by omega)
      cases M r (C[k]'hkC) <;> simp <;> omega
  have h11 := haux 11 (by omega)
  rw [List.take_of_length_le (by omega)] at h11
  exact h11

theorem pc11_or2_add_common {n : Nat} (M : Fin n → Fin n → Bool) (r1 r2 : Fin n)
    (C : List (Fin n)) (hClen : C.length = 11) :
    pc11 (missRow M r1 C ||| missRow M r2 C) +
      (C.filter fun c => M r1 c && M r2 c).length = 11 := by
  have haux : ∀ k, k ≤ C.length →
      pcK k (missRow M r1 C ||| missRow M r2 C) +
        ((C.take k).filter fun c => M r1 c && M r2 c).length = k := by
    intro k
    induction k with
    | zero => intro _; simp [pcK]
    | succ k ih =>
      intro hk
      have hkC : k < C.length := by omega
      rw [pcK, Nat.testBit_or, missRow_testBit, missRow_testBit]
      simp only [hkC, ↓reduceDIte]
      rw [List.take_succ_eq_append_getElem hkC, List.filter_append, List.length_append,
        List.filter_cons]
      have hih := ih (by omega)
      cases M r1 (C[k]'hkC) <;> cases M r2 (C[k]'hkC) <;> simp <;> omega
  have h11 := haux 11 (by omega)
  rw [List.take_of_length_le (by omega)] at h11
  exact h11

theorem pc11_or3_add_common {n : Nat} (M : Fin n → Fin n → Bool) (r1 r2 r3 : Fin n)
    (C : List (Fin n)) (hClen : C.length = 11) :
    pc11 (missRow M r1 C ||| missRow M r2 C ||| missRow M r3 C) +
      (C.filter fun c => M r1 c && M r2 c && M r3 c).length = 11 := by
  have haux : ∀ k, k ≤ C.length →
      pcK k (missRow M r1 C ||| missRow M r2 C ||| missRow M r3 C) +
        ((C.take k).filter fun c => M r1 c && M r2 c && M r3 c).length = k := by
    intro k
    induction k with
    | zero => intro _; simp [pcK]
    | succ k ih =>
      intro hk
      have hkC : k < C.length := by omega
      rw [pcK, Nat.testBit_or, Nat.testBit_or, missRow_testBit, missRow_testBit, missRow_testBit]
      simp only [hkC, ↓reduceDIte]
      rw [List.take_succ_eq_append_getElem hkC, List.filter_append, List.length_append,
        List.filter_cons]
      have hih := ih (by omega)
      cases M r1 (C[k]'hkC) <;> cases M r2 (C[k]'hkC) <;>
        cases M r3 (C[k]'hkC) <;> simp <;> omega
  have h11 := haux 11 (by omega)
  rw [List.take_of_length_le (by omega)] at h11
  exact h11

theorem holes_encodeRows {n : Nat} (M : Fin n → Fin n → Bool) (R C : List (Fin n))
    {j : Nat} (hj : j < C.length) :
    holes j (encodeRows M R C) + (R.filter fun r => M r (C[j]'hj)).length = R.length := by
  induction R with
  | nil => simp [encodeRows, holes]
  | cons r rs ih =>
    unfold encodeRows at ih ⊢
    simp only [List.map_cons, holes, one_and_shiftRight, missRow_testBit,
      hj, ↓reduceDIte, List.filter_cons, List.length_cons]
    cases M r (C[j]'hj) <;> simp <;> omega

theorem totalCost_encodeRows {n : Nat} (M : Fin n → Fin n → Bool) (R C : List (Fin n))
    (hClen : C.length = 11) :
    totalCost (encodeRows M R C) + (R.map fun r => (C.filter fun c => M r c).length).sum =
      11 * R.length := by
  induction R with
  | nil => simp [encodeRows, totalCost]
  | cons r rs ih =>
    unfold encodeRows at ih ⊢
    simp only [List.map_cons, totalCost, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := pc11_missRow_add_ones M r C hClen
    omega

/-- Any nonempty finite family of fixed-length lists has a `lexLt`-minimal element. -/
private theorem exists_lex_min (L : List (List Nat)) (hne : L ≠ []) :
    ∃ W ∈ L, ∀ W' ∈ L, ¬ lexLt W' W := by
  induction L with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self, fun W' hW' => ?_⟩
      simp at hW'; subst hW'; exact lexLt_irrefl _
    | cons b bs =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases hlt : lexLt a m
      · refine ⟨a, List.mem_cons_self, fun W' hW' => ?_⟩
        rcases List.mem_cons.mp hW' with rfl | h'
        · exact lexLt_irrefl _
        · intro hbad; exact hmin W' h' (lexLt_trans hbad hlt)
      · refine ⟨m, List.mem_cons_of_mem a hm, fun W' hW' => ?_⟩
        rcases List.mem_cons.mp hW' with rfl | h'
        · exact hlt
        · exact hmin W' h'

/-- Self-contained enumeration of all permutations of a list. -/
private def insertEverywhere {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private def allPerms {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (insertEverywhere x)

private theorem insertEverywhere_perm {α : Type*} (x : α) (L M : List α)
    (h : M ∈ insertEverywhere x L) : M.Perm (x :: L) := by
  induction L generalizing M with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at h
    subst h; exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨M', hM', rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (ih M' hM')).trans (List.Perm.swap x y ys)

private theorem mem_insertEverywhere_of_perm {α : Type*} (x : α) (L : List α) :
    ∀ (pre suf : List α), pre ++ suf = L → pre ++ x :: suf ∈ insertEverywhere x L := by
  intro pre
  induction pre generalizing L with
  | nil =>
    intro suf hsuf; subst hsuf
    cases suf <;> simp [insertEverywhere]
  | cons y ys ih =>
    intro suf hsuf
    cases L with
    | nil => simp at hsuf
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, rfl⟩
      simp only [insertEverywhere, List.mem_cons, List.mem_map]
      right
      exact ⟨ys ++ x :: suf, ih (ys ++ suf) suf rfl, rfl⟩

private theorem mem_allPerms_iff {α : Type*} {L M : List α} :
    M ∈ allPerms L ↔ M.Perm L := by
  constructor
  · induction L generalizing M with
    | nil => simp only [allPerms, List.mem_singleton]; rintro rfl; exact List.Perm.refl _
    | cons x xs ih =>
      intro h
      obtain ⟨M', hM', hins⟩ := List.mem_flatMap.mp h
      exact (insertEverywhere_perm x M' M hins).trans (List.Perm.cons x (ih hM'))
  · induction L generalizing M with
    | nil =>
      intro h
      have := List.Perm.nil_eq h.symm
      subst this; simp [allPerms]
    | cons x xs ih =>
      intro h
      have hx : x ∈ M := h.mem_iff.mpr List.mem_cons_self
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
      have hsub : (pre ++ suf).Perm xs := by
        have h1 : (x :: (pre ++ suf)).Perm (pre ++ x :: suf) := List.perm_middle.symm
        exact (List.perm_cons x).mp (h1.trans h)
      exact List.mem_flatMap.mpr ⟨pre ++ suf, ih hsub, mem_insertEverywhere_of_perm x _ pre suf rfl⟩

private theorem exists_perm_of_map_perm {α β : Type*} {f : α → β} {L : List α} {V : List β}
    (h : V.Perm (L.map f)) : ∃ R' : List α, R'.Perm L ∧ R'.map f = V := by
  generalize hM : L.map f = M at h
  induction h generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨[], List.Perm.refl _, rfl⟩
    | cons _ _ => simp at hM
  | cons y _ ih =>
    cases L with
    | nil => simp at hM
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq] at hM
      obtain ⟨rfl, hM'⟩ := hM
      obtain ⟨R', hR', heq⟩ := ih hM'
      exact ⟨a :: R', List.Perm.cons a hR', by simp [heq]⟩
  | swap y1 y2 l =>
    cases L with
    | nil => simp at hM
    | cons a as =>
      cases as with
      | nil => simp at hM
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hM
        obtain ⟨rfl, rfl, rfl⟩ := hM
        exact ⟨b :: a :: bs, List.Perm.swap a b bs, rfl⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨R2, hR2, heq2⟩ := ih2 hM
    obtain ⟨R1, hR1, heq1⟩ := ih1 heq2
    exact ⟨R1, hR1.trans hR2, heq1⟩

/-- Given `R0` and `C0` (`C0.length = 11`), there exist permutations `R ~ R0` and `C ~ C0`
whose encoding `encodeRows M R C` is `Optimal`. -/
theorem exists_optimal_perm {n : Nat} (M : Fin n → Fin n → Bool) (R0 C0 : List (Fin n))
    (hClen : C0.length = 11) :
    ∃ R C : List (Fin n), R.Perm R0 ∧ C.Perm C0 ∧ Optimal (encodeRows M R C) := by
  let allEnc : List (List Nat) :=
    (allPerms R0).flatMap fun R => (allPerms C0).map fun C => encodeRows M R C
  have hne : allEnc ≠ [] := by
    have hR0 : R0 ∈ allPerms R0 := mem_allPerms_iff.mpr (List.Perm.refl _)
    have hC0 : C0 ∈ allPerms C0 := mem_allPerms_iff.mpr (List.Perm.refl _)
    intro heq
    have hmem : encodeRows M R0 C0 ∈ allEnc :=
      List.mem_flatMap.mpr ⟨R0, hR0, List.mem_map.mpr ⟨C0, hC0, rfl⟩⟩
    rw [heq] at hmem; simp at hmem
  obtain ⟨W, hWmem, hWmin⟩ := exists_lex_min allEnc hne
  obtain ⟨R, hRmem, hCex⟩ := List.mem_flatMap.mp hWmem
  obtain ⟨C, hCmem, rfl⟩ := List.mem_map.mp hCex
  have hRperm : R.Perm R0 := mem_allPerms_iff.mp hRmem
  have hCperm : C.Perm C0 := mem_allPerms_iff.mp hCmem
  have hClen' : C.length = 11 := hCperm.length_eq.trans hClen
  refine ⟨R, C, hRperm, hCperm, ?_⟩
  intro V Q hV hQ hlt
  obtain ⟨R', hR'perm, hR'eq⟩ := exists_perm_of_map_perm hV
  have hCne : 0 < n := by
    cases C with | nil => simp at hClen' | cons c _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  let C' : List (Fin n) := Q.map fun j => C.getD j ⟨0, hCne⟩
  have hC'perm : C'.Perm C := by
    have hCrange : (List.range 11).map (fun j => C.getD j ⟨0, hCne⟩) = C := by
      apply List.ext_getElem (by simp [hClen'])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    exact hCrange ▸ hQ.map (fun j => C.getD j ⟨0, hCne⟩)
  have hmap_eq : V.map (fun m => remask m Q) = encodeRows M R' C' := by
    rw [← hR'eq]
    simp only [encodeRows, List.map_map]
    apply List.map_congr_left
    intro r _
    exact remask_missRow M r C hClen' Q hQ
  rw [hmap_eq] at hlt
  have hin : encodeRows M R' C' ∈ allEnc :=
    List.mem_flatMap.mpr ⟨R', mem_allPerms_iff.mpr (hR'perm.trans hRperm),
      List.mem_map.mpr ⟨C', mem_allPerms_iff.mpr (hC'perm.trans hCperm), rfl⟩⟩
  exact hWmin _ hin hlt

/-- Column bitmask of column `c` with pivot row `p` at bit 0 and residual rows `R` at bits `1..n-1`. -/
def colBits {n : Nat} (M : Fin n → Fin n → Bool) (p : Fin n) (R : List (Fin n)) (c : Fin n) : Nat :=
  let rec go (bit : Nat) : List (Fin n) → Nat
    | [] => if M p c then 1 else 0
    | r :: rs =>
      let rest := go (bit + 1) rs
      if M r c then rest ||| (1 <<< bit) else rest
  go 1 R

theorem colBits_lt {n : Nat} (M : Fin n → Fin n → Bool) (p : Fin n) (R : List (Fin n)) (c : Fin n) :
    colBits M p R c < 2 ^ (R.length + 1) := by
  have hgo : ∀ (bit : Nat) (L : List (Fin n)), 1 ≤ bit →
      colBits.go M p c bit L < 2 ^ (bit + L.length) := by
    intro bit L
    induction L generalizing bit with
    | nil =>
      intro hbit
      simp only [colBits.go, List.length_nil, Nat.add_zero]
      have h2 : 2 ≤ 2 ^ bit := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) hbit
      cases M p c <;> simp <;> omega
    | cons r rs ih =>
      intro hbit
      simp only [colBits.go, List.length_cons]
      have hrec : colBits.go M p c (bit + 1) rs < 2 ^ (bit + (rs.length + 1)) := by
        have := ih (bit + 1) (by omega)
        rwa [show bit + 1 + rs.length = bit + (rs.length + 1) by omega] at this
      cases M r c
      · exact hrec
      · simp only [↓reduceIte]
        have hsh : 1 <<< bit < 2 ^ (bit + (rs.length + 1)) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        exact Nat.or_lt_two_pow hrec hsh
  have := hgo 1 R (Nat.le_refl 1)
  rwa [Nat.add_comm] at this

theorem colBits_testBit {n : Nat} (M : Fin n → Fin n → Bool) (p : Fin n) (R : List (Fin n))
    (c : Fin n) (k : Nat) :
    (colBits M p R c).testBit k =
      if k = 0 then M p c
      else if h : k - 1 < R.length then M (R[k - 1]'h) c else false := by
  have hgo : ∀ (bit : Nat) (L : List (Fin n)), 1 ≤ bit →
      (colBits.go M p c bit L).testBit k =
        if k = 0 then M p c
        else if h : bit ≤ k ∧ k - bit < L.length then M (L[k - bit]'h.2) c else false := by
    intro bit L
    induction L generalizing bit with
    | nil =>
      intro _
      simp only [colBits.go, List.length_nil, Nat.not_lt_zero, and_false, dite_false]
      cases hMp : M p c <;> cases k <;> simp [Nat.testBit_zero, Nat.testBit_succ]
    | cons r rs ih =>
      intro hbit
      have hrec := ih (bit + 1) (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        have hne : bit ≠ 0 := by omega
        simp only [colBits.go, List.length_cons]
        cases hMr : M r c
        · simp [hrec]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, hne, decide_false, Bool.or_false, hrec]
      · by_cases hkb : k = bit
        · rw [hkb]
          have hne0 : bit ≠ 0 := by omega
          have hlt0 : ¬ (bit + 1 ≤ bit ∧ bit - (bit + 1) < rs.length) := by omega
          have hrec' : (colBits.go M p c (bit + 1) rs).testBit bit = false := by
            rw [hkb] at hrec
            rw [hrec]; simp [hne0, hlt0]
          have hcond : bit ≤ bit ∧ bit - bit < rs.length + 1 := by omega
          simp only [colBits.go, List.length_cons, hne0, ↓reduceIte, hcond, ↓reduceDIte,
            Nat.sub_self, List.getElem_cons_zero]
          cases hMr : M r c
          · simp [hrec']
          · simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, hrec']
        · have hne : ¬ (bit = k) := fun h => hkb h.symm
          have hstep : (colBits.go M p c bit (r :: rs)).testBit k =
              (colBits.go M p c (bit + 1) rs).testBit k := by
            simp only [colBits.go]
            cases M r c
            · rfl
            · simp [Nat.testBit_or, Nat.shiftLeft_eq, hne]
          rw [hstep, hrec]
          simp only [List.length_cons, hk0, ↓reduceIte]
          by_cases hgt : bit + 1 ≤ k ∧ k - (bit + 1) < rs.length
          · have hgt2 : bit ≤ k ∧ k - bit < rs.length + 1 := by omega
            simp only [hgt, hgt2, ↓reduceDIte]
            have hidx : k - bit = (k - (bit + 1)) + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
          · have hgt2 : ¬ (bit ≤ k ∧ k - bit < rs.length + 1) := by omega
            simp only [hgt, hgt2, ↓reduceDIte]
  have h1 := hgo 1 R (Nat.le_refl 1)
  rw [colBits, h1]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    have hge : 1 ≤ k := by omega
    by_cases hlt : k - 1 < R.length
    · simp [hge, hlt]
    · simp [hlt]

/-- `colMaskOfRows (encodeRows M R C) j = colBits M p R (C[j])` when `M p (C[j]) = true`. -/
theorem colMaskOfRows_encodeRows {n : Nat} (M : Fin n → Fin n → Bool) (p : Fin n)
    (R C : List (Fin n)) {j : Nat} (hj : j < C.length) (hp : M p (C[j]'hj) = true) :
    colMaskOfRows (encodeRows M R C) j = colBits M p R (C[j]'hj) := by
  unfold colMaskOfRows colBits
  have hgo : ∀ (bit : Nat) (L : List (Fin n)),
      colMaskOfRows.go j bit (L.map (fun r => missRow M r C)) =
        colBits.go M p (C[j]'hj) bit L := by
    intro bit L
    induction L generalizing bit with
    | nil => simp [colMaskOfRows.go, colBits.go, hp]
    | cons r rs ih =>
      simp only [List.map_cons, colMaskOfRows.go, colBits.go, ih (bit + 1),
        missRow_testBit, dif_pos hj]
      cases M r (C[j]'hj) <;> simp
  exact hgo 1 R

/-- `pcK n (colBits M p R c) = colDeg M c` when `(p :: R).Perm (List.finRange n)`. -/
theorem pcK_colBits_eq_colDeg {n : Nat} (M : Fin n → Fin n → Bool) (p : Fin n) (R : List (Fin n))
    (hperm : (p :: R).Perm (List.finRange n)) (c : Fin n) :
    pcK n (colBits M p R c) = colDeg M c := by
  have hlen : R.length + 1 = n := by
    have := hperm.length_eq
    simp [List.length_finRange] at this
    omega
  have hpc_list : ∀ k, k ≤ n →
      pcK k (colBits M p R c) =
        (((p :: R).take k).map fun r => if M r c = true then 1 else 0).sum := by
    intro k
    induction k with
    | zero => intro _; simp [pcK]
    | succ k ih =>
      intro hk
      rw [pcK, ih (by omega), List.take_succ_eq_append_getElem (by simp; omega),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        colBits_testBit]
      cases k with
      | zero => simp
      | succ k' =>
        have hlt : k' < R.length := by omega
        simp [hlt]
  rw [hpc_list n (Nat.le_refl n)]
  have htake : (p :: R).take n = p :: R := List.take_of_length_le (by simp; omega)
  rw [htake]
  have hsum_perm : ((p :: R).map fun r => if M r c = true then 1 else 0).sum =
      ((List.finRange n).map fun r => if M r c = true then 1 else 0).sum :=
    (hperm.map _).sum_eq
  rw [hsum_perm, colDeg_eq_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

/-- Intersection popcount of four `colBits` masks equals number of common `1`-rows. -/
theorem pcK_and4_colBits_le_three {n : Nat} {M : Fin n → Fin n → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (p : Fin n) (R : List (Fin n))
    (hperm : (p :: R).Perm (List.finRange n))
    {c0 c1 c2 c3 : Fin n} (hnd : [c0, c1, c2, c3].Nodup) :
    pcK n (colBits M p R c0 &&& colBits M p R c1 &&& colBits M p R c2 &&& colBits M p R c3) ≤ 3 := by
  have hlen : R.length + 1 = n := by
    have := hperm.length_eq; simp [List.length_finRange] at this; omega
  let m := colBits M p R c0 &&& colBits M p R c1 &&& colBits M p R c2 &&& colBits M p R c3
  have hpc_list : ∀ k, k ≤ n →
      pcK k m = (((p :: R).take k).map fun r =>
        if M r c0 = true ∧ M r c1 = true ∧ M r c2 = true ∧ M r c3 = true then 1 else 0).sum := by
    intro k
    induction k with
    | zero => intro _; simp [pcK]
    | succ k ih =>
      intro hk
      rw [pcK, ih (by omega), List.take_succ_eq_append_getElem (by simp; omega),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hm_bit : m.testBit k =
          (M ((p :: R)[k]'(by simp; omega)) c0 &&
           M ((p :: R)[k]'(by simp; omega)) c1 &&
           M ((p :: R)[k]'(by simp; omega)) c2 &&
           M ((p :: R)[k]'(by simp; omega)) c3) := by
        simp only [m, Nat.testBit_and, colBits_testBit]
        cases k with
        | zero => simp
        | succ k' =>
          have hlt : k' < R.length := by omega
          simp [hlt]
      rw [hm_bit]
      cases M ((p :: R)[k]'(by simp; omega)) c0 <;>
        cases M ((p :: R)[k]'(by simp; omega)) c1 <;>
        cases M ((p :: R)[k]'(by simp; omega)) c2 <;>
        cases M ((p :: R)[k]'(by simp; omega)) c3 <;> rfl
  rw [hpc_list n (Nat.le_refl n), List.take_of_length_le (by simp; omega)]
  have hsum_perm := (hperm.map fun r =>
    if M r c0 = true ∧ M r c1 = true ∧ M r c2 = true ∧ M r c3 = true then 1 else 0).sum_eq
  rw [hsum_perm, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  -- Apply common4_le_three to transpose M and column set {c0, c1, c2, c3}!
  let B : Finset (Fin n) := [c0, c1, c2, c3].toFinset
  have hBcard : B.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have h4 := common4_le_three (transpose_free hfree) hBcard
  have heq : (∑ r : Fin n, if M r c0 = true ∧ M r c1 = true ∧ M r c2 = true ∧ M r c3 = true then 1 else 0) =
      (Finset.univ.filter fun r : Fin n => ∀ c ∈ B, transpose M c r = true).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    simp [B, transpose]
  rw [heq]
  exact h4

/-- Insertion sort into descending order by `f : α → Nat`. -/
def sortDescBy {α : Type*} (f : α → Nat) : List α → List α
  | [] => []
  | a :: as =>
    let rec ins (x : α) : List α → List α
      | [] => [x]
      | y :: ys => if f y ≤ f x then x :: y :: ys else y :: ins x ys
    ins a (sortDescBy f as)

private theorem sortDescBy_ins_perm {α : Type*} (f : α → Nat) (x : α) (M : List α) :
    (sortDescBy.ins f x M).Perm (x :: M) := by
  induction M with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold sortDescBy.ins
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortDescBy_perm {α : Type*} (f : α → Nat) (L : List α) :
    (sortDescBy f L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (sortDescBy_ins_perm f a _).trans (List.Perm.cons a ih)

theorem sortDescBy_pairwise {α : Type*} (f : α → Nat) (L : List α) :
    (sortDescBy f L).Pairwise fun a b => f b ≤ f a := by
  have hins : ∀ x (M : List α), M.Pairwise (fun a b => f b ≤ f a) →
      (sortDescBy.ins f x M).Pairwise fun a b => f b ≤ f a := by
    intro x M
    induction M with
    | nil => intro _; simp [sortDescBy.ins]
    | cons y ys ih =>
      intro hM
      unfold sortDescBy.ins
      split
      · rename_i hle
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hM⟩
        rcases List.mem_cons.mp hz with rfl | hzm
        · exact hle
        · exact Nat.le_trans ((List.pairwise_cons.mp hM).1 z hzm) hle
      · rename_i hgt
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (List.pairwise_cons.mp hM).2⟩
        have hmem : z ∈ x :: ys := (sortDescBy_ins_perm f x ys).subset hz
        rcases List.mem_cons.mp hmem with rfl | hzm
        · omega
        · exact (List.pairwise_cons.mp hM).1 z hzm
  induction L with
  | nil => simp [sortDescBy]
  | cons a as ih => exact hins a _ ih

/-- Master bridge theorem: given a verified walk cover (`Job cfg terms [] (startMask cfg)`)
and verified completion refutations for all terminals (`all_no_comp`), NO `K_{4,4}`-free
`n x n` matrix of weight `>= target` and minimum row/column degree `>= delta` can have
a pivot row `p` and 11 distinct neighbor columns `C0` with residual load `>= 11 * cfg.R - cfg.maxTotalZ`. -/
theorem no_heavy_marked11
    {n delta target : Nat} {cfg : Cfg} {terms : Array (List Nat)}
    (hn : n = cfg.R + 1)
    (hmaxZ : cfg.maxZ = n - delta)
    (hpair : ∀ k, k * (delta - 3) ≤ 3 * (n - 3) → cfg.pairMinZ ≤ 11 - k)
    (hwalk : Job cfg terms [] (startMask cfg))
    (hcomp : ∀ (i : Nat) (hi : i < terms.size), NoCompletion n target (colsOfRows n (terms[i]'hi)))
    {M : Fin n → Fin n → Bool}
    (hfree : ¬ RectHasAllOnes 4 M)
    (hwt : rectWeight M = target)
    (hrowMin : ∀ i : Fin n, delta ≤ rowDeg M i)
    (hcolMin : ∀ j : Fin n, delta ≤ colDeg M j)
    {p : Fin n} {C0 : Finset (Fin n)}
    (hC0card : C0.card = 11)
    (hC0occ : ∀ c ∈ C0, M p c = true)
    (hload : 11 * cfg.R - cfg.maxTotalZ + 11 ≤ ∑ c ∈ C0, colDeg M c) :
    False := by
  -- 1. Build R0 = (List.finRange n).erase p and C0_list = C0.toList, and find optimal perms R, C.
  let R0 : List (Fin n) := (List.finRange n).erase p
  let C0_list : List (Fin n) := C0.toList
  have hC0len : C0_list.length = 11 := C0.length_toList.trans hC0card
  obtain ⟨R, C, hRperm, hCperm, hOpt⟩ := exists_optimal_perm M R0 C0_list hC0len
  have hClen : C.length = 11 := hCperm.length_eq.trans hC0len
  have hCnd : C.Nodup := hCperm.nodup_iff.mpr C0.nodup_toList
  have hpR_perm : (p :: R).Perm (List.finRange n) := by
    have hp_mem : p ∈ List.finRange n := List.mem_finRange p
    exact (List.Perm.cons p hRperm).trans (List.perm_cons_erase hp_mem).symm
  have hRnd : R.Nodup := (List.nodup_cons.mp (hpR_perm.nodup_iff.mpr (List.nodup_finRange n))).2
  have hp_not_R : p ∉ R := (List.nodup_cons.mp (hpR_perm.nodup_iff.mpr (List.nodup_finRange n))).1
  have hRlen : R.length = cfg.R := by
    have := hpR_perm.length_eq; simp [List.length_finRange] at this; omega
  have hCocc : ∀ c ∈ C, M p c = true := fun c hc =>
    hC0occ c (Finset.mem_toList.mp (hCperm.subset hc))
  let W := encodeRows M R C
  -- 2. Prove Valid cfg W
  have hValid : Valid cfg W := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [W, encodeRows, hRlen]
    · intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      have := missRow_lt M r C
      rw [hClen] at this
      exact this
    · intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      have hpc := pc11_missRow_add_ones M r C hClen
      -- Number of zeros of row r in C <= total zeros of row r in Fin n <= n - delta = maxZ
      have hrow_r := hrowMin r
      have hsub_zeros : (C.filter fun c => !(M r c)).length ≤
          (Finset.univ.filter fun c : Fin n => M r c = false).card := by
        have h1 : (C.filter fun c => !(M r c)).toFinset ⊆
            Finset.univ.filter fun c : Fin n => M r c = false := by
          intro c hc
          have ⟨_, hnc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by cases h : M r c <;> simp_all⟩
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hCnd)]
        exact Finset.card_le_card h1
      have hcompl_C : (C.filter fun c => M r c).length + (C.filter fun c => !(M r c)).length = 11 := by
        have haux : ∀ L : List (Fin n),
            (L.filter fun c => M r c).length + (L.filter fun c => !(M r c)).length = L.length := by
          intro L; induction L with
          | nil => simp
          | cons c cs ih => cases hMc : M r c <;> simp [hMc, ih] <;> omega
        rw [haux C, hClen]
      have hcompl_U : rowDeg M r + (Finset.univ.filter fun c : Fin n => M r c = false).card = n := by
        unfold rowDeg
        have hdisj : Disjoint (Finset.univ.filter fun c : Fin n => M r c = true)
            (Finset.univ.filter fun c : Fin n => M r c = false) := by
          rw [Finset.disjoint_filter]; intro c _ h1 h2; rw [h1] at h2; contradiction
        rw [← Finset.card_union_of_disjoint hdisj]
        have hun : (Finset.univ.filter fun c : Fin n => M r c = true) ∪
            (Finset.univ.filter fun c : Fin n => M r c = false) = Finset.univ := by
          ext c; simp
        rw [hun, Finset.card_univ, Fintype.card_fin]
      omega
    · intro x y hsub
      obtain ⟨S, hSsub, hSmap⟩ := List.sublist_map_iff.mp hsub
      obtain ⟨r1, T1, rfl, rfl, hT1⟩ := List.map_eq_cons_iff.mp hSmap.symm
      obtain ⟨r2, T2, rfl, rfl, hT2⟩ := List.map_eq_cons_iff.mp hT1
      obtain rfl := List.map_eq_nil_iff.mp hT2
      have hSnd : [r1, r2].Nodup := hSsub.nodup hRnd
      have hr12 : r1 ≠ r2 := by simp at hSnd; exact hSnd
      have hr1p : r1 ≠ p := fun h => hp_not_R (h ▸ hSsub.subset (by simp))
      have hr2p : r2 ≠ p := fun h => hp_not_R (h ▸ hSsub.subset (by simp))
      let A : Finset (Fin n) := {p, r1, r2}
      have hAcard : A.card = 3 := by simp [A, hr1p.symm, hr2p.symm, hr12]
      let Scols : Finset (Fin n) := (C.filter fun c => M r1 c && M r2 c).toFinset
      have hScard : Scols.card = (C.filter fun c => M r1 c && M r2 c).length :=
        List.toFinset_card_of_nodup (List.Nodup.filter _ hCnd)
      have h3b := common3_bound (delta := delta) hfree hAcard (S := Scols)
        (fun c hc a ha => by
          have ⟨hcC, hM12⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
          simp only [Bool.and_eq_true] at hM12
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hCocc c hcC
          · exact hM12.1
          · exact hM12.2)
        (fun c _ => hcolMin c)
      have hpair_le := hpair Scols.card h3b
      have hor2 := pc11_or2_add_common M r1 r2 C hClen
      omega
    · intro x y z hsub
      obtain ⟨S, hSsub, hSmap⟩ := List.sublist_map_iff.mp hsub
      obtain ⟨r1, T1, rfl, rfl, hT1⟩ := List.map_eq_cons_iff.mp hSmap.symm
      obtain ⟨r2, T2, rfl, rfl, hT2⟩ := List.map_eq_cons_iff.mp hT1
      obtain ⟨r3, T3, rfl, rfl, hT3⟩ := List.map_eq_cons_iff.mp hT2
      obtain rfl := List.map_eq_nil_iff.mp hT3
      have hSnd : [r1, r2, r3].Nodup := hSsub.nodup hRnd
      have hr12 : r1 ≠ r2 := by simp at hSnd; exact hSnd.1.1
      have hr13 : r1 ≠ r3 := by simp at hSnd; exact hSnd.1.2
      have hr23 : r2 ≠ r3 := by simp at hSnd; exact hSnd.2
      have hr1p : r1 ≠ p := fun h => hp_not_R (h ▸ hSsub.subset (by simp))
      have hr2p : r2 ≠ p := fun h => hp_not_R (h ▸ hSsub.subset (by simp))
      have hr3p : r3 ≠ p := fun h => hp_not_R (h ▸ hSsub.subset (by simp))
      let A : Finset (Fin n) := {p, r1, r2, r3}
      have hAcard : A.card = 4 := by
        simp [A, hr1p.symm, hr2p.symm, hr3p.symm, hr12, hr13, hr23]
      have h4 := common4_le_three hfree hAcard
      let Scols : Finset (Fin n) := (C.filter fun c => M r1 c && M r2 c && M r3 c).toFinset
      have hScard : Scols.card = (C.filter fun c => M r1 c && M r2 c && M r3 c).length :=
        List.toFinset_card_of_nodup (List.Nodup.filter _ hCnd)
      have hsub4 : Scols ⊆ Finset.univ.filter fun c : Fin n => ∀ a ∈ A, M a c = true := by
        intro c hc
        have ⟨hcC, hM123⟩ := List.mem_filter.mp (List.mem_toFinset.mp hc)
        simp only [Bool.and_eq_true] at hM123
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun a ha => ?_⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact hCocc c hcC
        · exact hM123.1.1
        · exact hM123.1.2
        · exact hM123.2
      have hle3 : (C.filter fun c => M r1 c && M r2 c && M r3 c).length ≤ 3 :=
        hScard ▸ Nat.le_trans (Finset.card_le_card hsub4) h4
      have hor3 := pc11_or3_add_common M r1 r2 r3 C hClen
      omega
    · -- totalCost W <= maxTotalZ from hload
      have htc := totalCost_encodeRows M R C hClen
      -- Relate (R.map fun r => (C.filter fun c => M r c).length).sum + 11 = ∑ c ∈ C0, colDeg M c
      have hsum_ones : (R.map fun r => (C.filter fun c => M r c).length).sum + 11 =
          ∑ c ∈ C0, colDeg M c := by
        have hCtoFin : C.toFinset = C0 := by
          ext c; simp [C0_list, hCperm.mem_iff]
        rw [← hCtoFin, List.sum_toFinset _ hCnd]
        have hcol_R : ∀ c ∈ C, colDeg M c = (R.filter fun r => M r c).length + 1 := by
          intro c hc
          rw [colDeg_eq_sum, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n),
            ← (hpR_perm.map _).sum_eq]
          simp only [List.map_cons, List.sum_cons, hCocc c hc, ↓reduceIte]
          have hflt : ∀ L : List (Fin n),
              (L.map fun r => if M r c = true then 1 else 0).sum = (L.filter fun r => M r c).length := by
            intro L; induction L with
            | nil => simp
            | cons r rs ih => cases hMr : M r c <;> simp [hMr, ih] <;> omega
          rw [hflt R]; omega
        have hCsum : (C.map (colDeg M)).sum = (C.map fun c => (R.filter fun r => M r c).length).sum + 11 := by
          have h1 : C.map (colDeg M) = C.map fun c => (R.filter fun r => M r c).length + 1 :=
            List.map_congr_left hcol_R
          rw [h1]
          have hadd1 : ∀ L : List (Fin n),
              (L.map fun c => (R.filter fun r => M r c).length + 1).sum =
                (L.map fun c => (R.filter fun r => M r c).length).sum + L.length := by
            intro L; induction L with
            | nil => simp
            | cons a as ih => simp [ih]; omega
          rw [hadd1 C, hClen]
        rw [hCsum]
        -- Swap double sum over R and C!
        have hswap : ∀ L : List (Fin n),
            (L.map fun r => (C.filter fun c => M r c).length).sum =
            (C.map fun c => (L.filter fun r => M r c).length).sum := by
          intro L
          induction L with
          | nil => simp
          | cons r rs ih =>
            rw [List.map_cons, List.sum_cons, ih]
            have hstep : ∀ K : List (Fin n),
                (K.filter fun c => M r c).length + (K.map fun c => (rs.filter fun x => M x c).length).sum =
                (K.map fun c => ((r :: rs).filter fun x => M x c).length).sum := by
              intro K; induction K with
              | nil => simp
              | cons c cs ihl =>
                rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                  List.filter_cons]
                cases hMr : M r c
                · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte, List.length_cons]; omega
            exact hstep C
        rw [hswap R]
      rw [hRlen] at htc
      change totalCost (encodeRows M R C) ≤ cfg.maxTotalZ
      omega
    · intro j hj
      have hjC : j < C.length := by omega
      have hhe := holes_encodeRows M R C hjC
      have hcol_j : colDeg M (C[j]'hjC) = (R.filter fun r => M r (C[j]'hjC)).length + 1 := by
        rw [colDeg_eq_sum, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n),
          ← (hpR_perm.map _).sum_eq]
        simp only [List.map_cons, List.sum_cons, hCocc _ (List.getElem_mem hjC), ↓reduceIte]
        have hflt : ∀ L : List (Fin n),
            (L.map fun r => if M r (C[j]'hjC) = true then 1 else 0).sum =
            (L.filter fun r => M r (C[j]'hjC)).length := by
          intro L; induction L with
          | nil => simp
          | cons r rs ih => cases hMr : M r (C[j]'hjC) <;> simp [hMr, ih] <;> omega
        rw [hflt R]; omega
      have hd := hcolMin (C[j]'hjC)
      change holes j (encodeRows M R C) ≤ cfg.maxZ
      omega
  -- 3. By walk completeness, W is in `terms`!
  have hSorted : Sorted W := optimal_sorted hOpt hValid.bd
  have hListed := hwalk W hValid hOpt hSorted (startMask_ok hValid)
  obtain ⟨ti, hti, hW_eq⟩ := hListed
  simp only [List.nil_append] at hW_eq
  -- 4. Build the remaining n - 11 columns sorted in descending colDeg order, giving HasCompletion!
  have hNoComp := hcomp ti hti
  rw [← hW_eq] at hNoComp
  -- Prove colsOfRows n W = C.toArray.map (colBits M p R)
  have hcols_eq : colsOfRows n W = C.toArray.map (colBits M p R) := by
    apply Array.ext
    · simp [colsOfRows, hClen]
    · intro j hj1 hj2
      simp only [colsOfRows, Array.getElem_map, List.getElem_toArray, List.getElem_range]
      have hjC : j < C.length := by simp [colsOfRows] at hj1; omega
      exact colMaskOfRows_encodeRows M p R C hjC (hCocc _ (List.getElem_mem hjC))
  let remCols : List (Fin n) := sortDescBy (colDeg M) ((List.finRange n).filter fun c => decide (c ∉ C))
  have hrem_perm : remCols.Perm ((List.finRange n).filter fun c => decide (c ∉ C)) :=
    sortDescBy_perm _ _
  have hrem_nd : remCols.Nodup :=
    hrem_perm.nodup_iff.mpr (List.Nodup.filter _ (List.nodup_finRange n))
  have hdisj_CR : ∀ a ∈ C, ∀ b ∈ remCols, a ≠ b := by
    intro a ha b hb hab
    subst hab
    have := (List.mem_filter.mp (hrem_perm.subset hb)).2
    simp [ha] at this
  have hCR_perm : (C ++ remCols).Perm (List.finRange n) := by
    have hnd_all : (C ++ remCols).Nodup := List.nodup_append.mpr ⟨hCnd, hrem_nd, hdisj_CR⟩
    exact (List.perm_ext_iff_of_nodup hnd_all (List.nodup_finRange n)).mpr fun c => by
      constructor
      · intro _; exact List.mem_finRange c
      · intro hc
        by_cases hcC : c ∈ C
        · exact List.mem_append_left _ hcC
        · exact List.mem_append_right _ (hrem_perm.mem_iff.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hcC⟩))
  have hrem_len : remCols.length = n - 11 := by
    have := hCR_perm.length_eq
    rw [List.length_append, hClen, List.length_finRange] at this
    omega
  -- Sum of weights of colsOfRows n W + sum of weights of remCols = rectWeight M >= target
  have hsum_marked : sumWeights n (colsOfRows n W) = (C.map (colDeg M)).sum := by
    rw [hcols_eq]
    unfold sumWeights
    rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray]
    have haux : ∀ (L : List (Fin n)) (acc : Nat),
        (L.map (colBits M p R)).foldl (fun a c => a + pcK n c) acc =
        acc + (L.map (colDeg M)).sum := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons c cs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih,
          pcK_colBits_eq_colDeg M p R hpR_perm c]
        omega
    simpa using haux C 0
  have hsum_all : (C.map (colDeg M)).sum + (remCols.map (colDeg M)).sum = rectWeight M := by
    rw [← List.sum_append, ← List.map_append, (hCR_perm.map _).sum_eq,
      rectWeight_eq_sum_colDeg, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n)]
  have he_le : sumWeights n (colsOfRows n W) ≤ target := by omega
  apply hNoComp (target - sumWeights n (colsOfRows n W)) (by omega)
  let extra : List Nat := remCols.map (colBits M p R)
  refine ⟨extra, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [extra, hrem_len, colsOfRows]
  · intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    have := colBits_lt M p R c
    rwa [show R.length + 1 = n by omega] at this
  · intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    rw [pcK_colBits_eq_colDeg M p R hpR_perm c]
    exact colDeg_le M c
  · have hp := sortDescBy_pairwise (colDeg M) ((List.finRange n).filter fun c => decide (c ∉ C))
    have hmap_p : (remCols.map (colBits M p R)).Pairwise fun u v => pcK n v ≤ pcK n u := by
      rw [List.pairwise_map]
      exact hp.imp fun h => by
        rw [pcK_colBits_eq_colDeg M p R hpR_perm, pcK_colBits_eq_colDeg M p R hpR_perm]
        exact h
    exact hmap_p
  · have hex_sum : (extra.map (pcK n)).sum = (remCols.map (colDeg M)).sum := by
      simp only [extra, List.map_map]
      congr 1; apply List.map_congr_left
      intro c _; exact pcK_colBits_eq_colDeg M p R hpR_perm c
    rw [hex_sum]
    omega
  · intro k hk
    have hk_rem : k < remCols.length := by simpa [extra] using hk
    intro a b c hab hbc hcs
    have hcat : colsOfRows n W ++ (extra.take k).toArray =
        (C ++ remCols.take k).toArray.map (colBits M p R) := by
      rw [hcols_eq]
      apply Array.ext'
      simp [extra, List.map_take]
    rw [hcat] at hcs ⊢
    have hcs' : c < (C ++ remCols.take k).length := by simpa using hcs
    have hget : ∀ idx (hidx : idx < (C ++ remCols.take k).length),
        ((C ++ remCols.take k).toArray.map (colBits M p R)).getD idx 0 =
        colBits M p R ((C ++ remCols.take k)[idx]'hidx) := by
      intro idx hidx
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hidx)]
      simp only [Option.getD_some, Array.getElem_map, List.getElem_toArray]
    rw [hget a (by omega), hget b (by omega), hget c hcs']
    have hex_k : extra[k]'hk = colBits M p R (remCols[k]'hk_rem) := by simp [extra]
    rw [hex_k]
    apply pcK_and4_colBits_le_three hfree p R hpR_perm
    -- Prove the 4 columns at indices a < b < c < 11 + k in (C ++ remCols) are pairwise distinct!
    have hnd_CR : (C ++ remCols).Nodup := hCR_perm.nodup_iff.mpr (List.nodup_finRange n)
    have hsub_idx : ∀ idx (hidx : idx < (C ++ remCols.take k).length),
        (C ++ remCols.take k)[idx]'hidx = (C ++ remCols)[idx]'(by
          simp only [List.length_append, List.length_take] at hidx ⊢; omega) := by
      intro idx hidx
      by_cases h1 : idx < C.length
      · rw [List.getElem_append_left h1, List.getElem_append_left h1]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_take]
    have hck : remCols[k]'hk_rem = (C ++ remCols)[C.length + k]'(by
        simp only [List.length_append]; omega) := by
      rw [List.getElem_append_right (by omega)]
      simp
    rw [hsub_idx a (by omega), hsub_idx b (by omega), hsub_idx c hcs', hck]
    have hlen_pre : (C ++ remCols.take k).length = C.length + k := by
      simp [List.length_take]; omega
    have hc_lt : c < C.length + k := by omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;>
      · have := (List.Nodup.getElem_inj_iff hnd_CR).mp h; omega

end Zarankiewicz1617.Projection

