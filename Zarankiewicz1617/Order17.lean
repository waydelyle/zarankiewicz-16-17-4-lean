import Zarankiewicz1617.Basic
import Zarankiewicz1617.Projection
import Zarankiewicz1617.Degrees17
import Zarankiewicz1617.Walk17.Root
import Zarankiewicz1617.Comp17.Root

/-!
Pure-kernel proof of `z(17, 17; 4, 4) <= 181` from `z(16, 16; 4, 4) <= 163`.

Uses:
1. Row/column deletion from `UpperBound 16 4 163` giving `z(16, 17; 4, 4) <= 173`,
   minimum degree `>= 9` at weight 182, and `minRowDeg + minColDeg >= 19`.
2. Computational Lemma 3 (`n = 17, load >= 106`, 39,674 symmetry cuts, 486 terminals,
   0 completions), giving missed signed weight `>= 6` for every high line (degree `>= 11`).
3. Pure-kernel degree-pair elimination (`Degrees17.no_feasible_degree_pair`) using
   one general Chvatal cut and 9 pure-`Nat` Lagrangian dual triples.
-/

namespace Zarankiewicz1617.Order17

open LeapsInBounds.Zarankiewicz
open Zarankiewicz1617.Basic
open Zarankiewicz1617.Projection
open Zarankiewicz1617.Degrees17

private theorem filter_true_add_false {n : Nat} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n => p i = true).card +
    (Finset.univ.filter fun i : Fin n => p i = false).card = n := by
  have hd : Disjoint (Finset.univ.filter fun i : Fin n => p i = true)
      (Finset.univ.filter fun i : Fin n => p i = false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; contradiction
  have hu : (Finset.univ.filter fun i : Fin n => p i = true) ∪
      (Finset.univ.filter fun i : Fin n => p i = false) = Finset.univ := by
    ext i; cases p i <;> simp
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]

private theorem filter_subset_true_add_false {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool) :
    (s.filter fun i => p i = true).card + (s.filter fun i => p i = false).card = s.card := by
  have hd : Disjoint (s.filter fun i => p i = true) (s.filter fun i => p i = false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; contradiction
  have hu : (s.filter fun i => p i = true) ∪ (s.filter fun i => p i = false) = s := by
    ext i; cases h : p i <;> simp [h]
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Lemma 3 (`n = 17, load >= 106`): in any `K_{4,4}`-free `17 x 17` matrix of weight 182
and minimum degree `>= 9`, any 11 neighbors of a pivot row have degree sum `<= 116`. -/
theorem lemma3_17 {M : Fin 17 → Fin 17 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 182)
    (hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 17, 9 ≤ colDeg M j)
    {p : Fin 17} {C0 : Finset (Fin 17)}
    (hC0card : C0.card = 11) (hC0occ : ∀ c ∈ C0, M p c = true) :
    ∑ c ∈ C0, colDeg M c ≤ 116 := by
  by_contra hgt
  exact no_heavy_marked11 (n := 17) (delta := 9) (target := 182) (cfg := cfg17)
    (terms := Case17.terminals) rfl rfl (fun k hk => by change 4 ≤ 11 - k; omega)
    Case17.Walk.walk_complete Case17.Comp.all_terminals_impossible
    hfree hwt hrowMin hcolMin hC0card hC0occ (by change 117 ≤ _; omega)

/-- Every high row `i` (degree `>= 11`) has total neighbor column degree `<= 10 * rowDeg i + 6`,
equivalently missed complementary weight satisfies `6 + ∑_{j ∉ N(i)} (17 - colDeg j) <= 7 * (17 - rowDeg i)`. -/
theorem high_row_missed_bound {M : Fin 17 → Fin 17 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 182)
    (hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 17, 9 ≤ colDeg M j)
    {i : Fin 17} (hi : 11 ≤ rowDeg M i) :
    6 + (∑ j : Fin 17, if M i j = false then 17 - colDeg M j else 0) ≤
      7 * (17 - rowDeg M i) := by
  -- Sort neighbor columns N(i) in descending colDeg order and take the top 11!
  let Nlist : List (Fin 17) := sortDescBy (colDeg M) ((List.finRange 17).filter fun j => M i j)
  have hNperm : Nlist.Perm ((List.finRange 17).filter fun j => M i j) := sortDescBy_perm _ _
  have hNnd : Nlist.Nodup := hNperm.nodup_iff.mpr (List.Nodup.filter _ (List.nodup_finRange 17))
  have hNsort : Nlist.Pairwise fun a b => colDeg M b ≤ colDeg M a := sortDescBy_pairwise _ _
  have hNlen : Nlist.length = rowDeg M i := by
    rw [hNperm.length_eq, ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 17))]
    unfold rowDeg
    apply Nat.le_antisymm
    · exact Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (List.mem_filter.mp (List.mem_toFinset.mp hj)).2⟩
    · exact Finset.card_le_card fun j hj =>
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange j, (Finset.mem_filter.mp hj).2⟩)
  let top11 := Nlist.take 11
  let rest := Nlist.drop 11
  have htop_len : top11.length = 11 := by simp [top11, hNlen]; omega
  have htop_nd : top11.Nodup := (List.take_sublist 11 Nlist).nodup hNnd
  let C0 : Finset (Fin 17) := top11.toFinset
  have hC0card : C0.card = 11 := (List.toFinset_card_of_nodup htop_nd).trans htop_len
  have hC0occ : ∀ c ∈ C0, M i c = true := by
    intro c hc
    have hcm := (List.take_sublist 11 Nlist).subset (List.mem_toFinset.mp hc)
    exact (List.mem_filter.mp (hNperm.subset hcm)).2
  have h116 : (top11.map (colDeg M)).sum ≤ 116 := by
    rw [← List.sum_toFinset _ htop_nd]
    exact lemma3_17 hfree hwt hrowMin hcolMin hC0card hC0occ
  -- Every column in rest has colDeg <= 10 (else all 11 in top11 have colDeg >= 11 => sum >= 121 > 116)
  have hrest10 : ∀ c ∈ rest, colDeg M c ≤ 10 := by
    intro c hc
    by_contra hgt
    have hc11 : 11 ≤ colDeg M c := by omega
    have htop11 : ∀ a ∈ top11, 11 ≤ colDeg M a := by
      intro a ha
      have hp := hNsort
      rw [← List.take_append_drop 11 Nlist, List.pairwise_append] at hp
      have hge := hp.2.2 a ha c hc
      omega
    have hsum121 : 121 ≤ (top11.map (colDeg M)).sum := by
      have haux : ∀ L : List (Fin 17), (∀ a ∈ L, 11 ≤ colDeg M a) → 11 * L.length ≤ (L.map (colDeg M)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hL; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
          have h1 := hL x List.mem_cons_self
          have h2 := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
          omega
      have := haux top11 htop11
      rw [htop_len] at this; exact this
    omega
  have hrest_sum : (rest.map (colDeg M)).sum ≤ 10 * (rowDeg M i - 11) := by
    have haux : ∀ L : List (Fin 17), (∀ a ∈ L, colDeg M a ≤ 10) → (L.map (colDeg M)).sum ≤ 10 * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hL; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
        have h1 := hL x List.mem_cons_self
        have h2 := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        omega
    have hrl : rest.length = rowDeg M i - 11 := by simp [rest, hNlen]
    simpa [hrl] using haux rest hrest10
  -- Total colDeg on N(i) <= 116 + 10 * (rowDeg i - 11) = 10 * rowDeg i + 6
  have hNsum_eq : (∑ j : Fin 17, if M i j = true then colDeg M j else 0) = (Nlist.map (colDeg M)).sum := by
    rw [← List.sum_toFinset _ hNnd]
    have htoF : Nlist.toFinset = Finset.univ.filter fun j : Fin 17 => M i j = true := by
      ext j; simp [hNperm.mem_iff]
    rw [htoF, Finset.sum_filter]
  have hNsum_le : (∑ j : Fin 17, if M i j = true then colDeg M j else 0) ≤ 10 * rowDeg M i + 6 := by
    rw [hNsum_eq, ← List.take_append_drop 11 Nlist, List.map_append, List.sum_append]
    change (top11.map (colDeg M)).sum + (rest.map (colDeg M)).sum ≤ _
    omega
  -- Complement identity:
  -- ∑_j (if M i j = false then (17 - colDeg j) else 0) + ∑_j (if M i j = false then colDeg j else 0)
  --   = 17 * (17 - rowDeg i)
  -- and ∑_j (if M i j = false then colDeg j else 0) + ∑_j (if M i j = true then colDeg j else 0) = 182
  have hsum_all : (∑ j : Fin 17, if M i j = true then colDeg M j else 0) +
      (∑ j : Fin 17, if M i j = false then colDeg M j else 0) = 182 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin 17, (if M i j = true then colDeg M j else 0) +
        (if M i j = false then colDeg M j else 0) = colDeg M j := by
      intro j; cases M i j <;> simp
    rw [Finset.sum_congr rfl fun j _ => hpt j, ← rectWeight_eq_sum_colDeg, hwt]
  have hsum_17 : (∑ j : Fin 17, if M i j = false then 17 - colDeg M j else 0) +
      (∑ j : Fin 17, if M i j = false then colDeg M j else 0) = 17 * (17 - rowDeg M i) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin 17, (if M i j = false then 17 - colDeg M j else 0) +
        (if M i j = false then colDeg M j else 0) = if M i j = false then 17 else 0 := by
      intro j; have hle := colDeg_le M j; cases M i j
      · simp; omega
      · simp
    rw [Finset.sum_congr rfl fun j _ => hpt j]
    have hcnt : (∑ j : Fin 17, if M i j = false then 17 else 0) =
        17 * (Finset.univ.filter fun j : Fin 17 => M i j = false).card := by
      rw [← Finset.sum_filter, sum_const_nat, Nat.mul_comm]
    rw [hcnt]
    have hcompl : rowDeg M i + (Finset.univ.filter fun j : Fin 17 => M i j = false).card = 17 :=
      filter_true_add_false (fun j : Fin 17 => M i j)
    have : (Finset.univ.filter fun j : Fin 17 => M i j = false).card = 17 - rowDeg M i := by omega
    rw [this]
  have hle17 := rowDeg_le M i
  omega

/-- Auxiliary: if `rows : List (Fin 17)` is sorted descending by `rowDeg M`,
then `findT 0 0 (rows.map (rowDeg M))` bounds the number of high rows missed by any high column. -/
private theorem high_col_misses_at_least_t {M : Fin 17 → Fin 17 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 182)
    (hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 17, 9 ≤ colDeg M j)
    {rows : List (Fin 17)} (hRperm : rows.Perm (List.finRange 17))
    (hRsort : rows.Pairwise fun a b => rowDeg M b ≤ rowDeg M a)
    {j : Fin 17} (hj : 11 ≤ colDeg M j) :
    findT 0 0 (rows.map (rowDeg M)) ≤
      ((Finset.univ.filter fun i : Fin 17 => 10 < rowDeg M i).filter fun i => M i j = false).card := by
  let H := Finset.univ.filter fun i : Fin 17 => 10 < rowDeg M i
  let missedH := H.filter fun i => M i j = false
  -- First prove: 6 <= ∑_{i ∈ missedH} (rowDeg M i - 10)
  have hsw6 : 6 ≤ ∑ i ∈ missedH, (rowDeg M i - 10) := by
    have htr := high_row_missed_bound (transpose_free hfree) (by rw [transpose_weight]; exact hwt)
      hcolMin hrowMin hj
    change 6 + (∑ i : Fin 17, if M i j = false then 17 - rowDeg M i else 0) ≤
      7 * (17 - colDeg M j) at htr
    -- Split Finset.univ into H and L = {i | ¬ (10 < rowDeg M i)}
    let L := Finset.univ.filter fun i : Fin 17 => ¬ (10 < rowDeg M i)
    have hdisj : Disjoint H L := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hunion : H ∪ L = Finset.univ := by
      ext i; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hsplit1 : (∑ i : Fin 17, if M i j = false then 17 - rowDeg M i else 0) =
        (∑ i ∈ H, if M i j = false then 17 - rowDeg M i else 0) +
        (∑ i ∈ L, if M i j = false then 17 - rowDeg M i else 0) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hsplit2 : 17 - colDeg M j =
        (H.filter fun i => M i j = false).card + (L.filter fun i => M i j = false).card := by
      have hcompl : colDeg M j + (Finset.univ.filter fun i : Fin 17 => M i j = false).card = 17 :=
        filter_true_add_false (fun i : Fin 17 => M i j)
      have hf : (Finset.univ.filter fun i : Fin 17 => M i j = false).card =
          (H.filter fun i => M i j = false).card + (L.filter fun i => M i j = false).card := by
        rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      omega
    -- On L, rowDeg i <= 10 so 17 - rowDeg i >= 7
    have hLge : 7 * (L.filter fun i => M i j = false).card ≤
        ∑ i ∈ L, if M i j = false then 17 - rowDeg M i else 0 := by
      rw [← Finset.sum_filter]
      calc 7 * (L.filter fun i => M i j = false).card
          = ∑ _i ∈ L.filter fun i => M i j = false, 7 := by rw [sum_const_nat, Nat.mul_comm]
        _ ≤ ∑ i ∈ L.filter fun i => M i j = false, (17 - rowDeg M i) := by
            apply sum_le_sum_nat; intro i hi
            have hiL := (Finset.mem_filter.mp hi).1
            have hnotH : ¬ (10 < rowDeg M i) := (Finset.mem_filter.mp hiL).2
            omega
    -- On missedH, (17 - rowDeg i) + (rowDeg i - 10) = 7
    have hHsum : (∑ i ∈ missedH, (17 - rowDeg M i)) + (∑ i ∈ missedH, (rowDeg M i - 10)) =
        7 * missedH.card := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ missedH, (17 - rowDeg M i) + (rowDeg M i - 10) = 7 := by
        intro i hi
        have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have h17 := rowDeg_le M i
        omega
      rw [Finset.sum_congr rfl hpt, sum_const_nat, Nat.mul_comm]
    have hHflt : (∑ i ∈ H, if M i j = false then 17 - rowDeg M i else 0) =
        ∑ i ∈ missedH, (17 - rowDeg M i) := by
      rw [← Finset.sum_filter]
    change 17 - colDeg M j = missedH.card + (L.filter fun i => M i j = false).card at hsplit2
    rw [hsplit1, hHflt, hsplit2, Nat.mul_add] at htr
    omega
  -- Now show: for any list `A` sorted descending, if a sublist `S` of high entries has excess sum >= 6,
  -- then `findT 0 0 A <= S.length`!
  let Slist := rows.filter fun i => decide (10 < rowDeg M i) && (M i j == false)
  have hSsub : Slist.Sublist rows := List.filter_sublist
  have hSnd : Slist.Nodup := hSsub.nodup (hRperm.nodup_iff.mpr (List.nodup_finRange 17))
  have hSfin : Slist.toFinset = missedH := by
    ext i
    simp only [Slist, missedH, H, List.mem_toFinset, List.mem_filter, hRperm.mem_iff,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Finset.mem_filter, Finset.mem_univ]
  have hSlen : Slist.length = missedH.card := by
    rw [← hSfin, List.toFinset_card_of_nodup hSnd]
  have hSsum : (Slist.map fun i => rowDeg M i - 10).sum = ∑ i ∈ missedH, (rowDeg M i - 10) := by
    rw [← hSfin, List.sum_toFinset _ hSnd]
  have hSall : ∀ i ∈ Slist, 10 < rowDeg M i := fun i hi => by
    have := (List.mem_filter.mp hi).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  -- Pure list lemma: for descending `A` and any sublist `B` of `A` with all elements > 10,
  -- `(B.map (· - 10)).sum <= ((A.take B.length).map (· - 10)).sum`!
  have hsub_le_take : ∀ (A B : List Nat), A.Pairwise (· ≥ ·) → B.Sublist A →
      (B.map (· - 10)).sum ≤ ((A.take B.length).map (· - 10)).sum := by
    intro A B hAsort hsub
    induction hsub with
    | slnil => simp
    | @cons l₁ l₂ a hsub ih =>
      cases l₁ with
      | nil => simp
      | cons b bs =>
        have hLsort := (List.pairwise_cons.mp hAsort).2
        have ha_ge : ∀ x ∈ l₂, x ≤ a := (List.pairwise_cons.mp hAsort).1
        have hih := ih hLsort
        have hstep : ∀ (k : Nat) (L : List Nat), (∀ x ∈ L, x ≤ a) →
            ((L.take (k + 1)).map (· - 10)).sum ≤ (((a :: L).take (k + 1)).map (· - 10)).sum := by
          intro k L hLa
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          by_cases hk : k < L.length
          · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            have h1 := hLa (L[k]'hk) (List.getElem_mem hk)
            omega
          · have heq : L.take (k + 1) = L.take k := by
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
            rw [heq]; omega
        exact Nat.le_trans hih (hstep bs.length l₂ ha_ge)
    | cons_cons a hsub ih =>
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hih := ih (List.pairwise_cons.mp hAsort).2
      omega
  -- And prove: if `A` has `acc < 6` and `acc + ((A.take k).map (· - 10)).sum >= 6`
  -- (with all entries of `A.take k` > 10), then `findT acc cnt A <= cnt + k`!
  have hfindT_le : ∀ (A : List Nat) (acc cnt k : Nat),
      acc < 6 → k ≤ A.length → (∀ a ∈ A.take k, 10 < a) →
      6 ≤ acc + ((A.take k).map (· - 10)).sum →
      findT acc cnt A ≤ cnt + k := by
    intro A
    induction A with
    | nil => intro acc cnt k _ _ _ _; simp [findT]
    | cons a as ih =>
      intro acc cnt k hacc hk hall hge
      cases k with
      | zero => simp at hge; omega
      | succ k' =>
        have ha10 : 10 < a := hall a (by simp)
        unfold findT
        simp only [ha10, ↓reduceIte]
        by_cases h6 : 6 ≤ acc + (a - 10)
        · simp only [h6, ↓reduceIte]; omega
        · simp only [h6, ↓reduceIte]
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hge hall
          have hih := ih (acc + (a - 10)) (cnt + 1) k' (by omega) (by simp at hk; omega)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by omega)
          omega
  -- Apply hfindT_le with A = rows.map (rowDeg M), k = Slist.length!
  have hA_sort : (rows.map (rowDeg M)).Pairwise (· ≥ ·) := List.pairwise_map.mpr hRsort
  have hB_sub : (Slist.map (rowDeg M)).Sublist (rows.map (rowDeg M)) := hSsub.map (rowDeg M)
  have htake_ge : 6 ≤ ((rows.map (rowDeg M)).take Slist.length |>.map (· - 10)).sum := by
    have h1 := hsub_le_take (rows.map (rowDeg M)) (Slist.map (rowDeg M)) hA_sort hB_sub
    simp only [List.length_map, List.map_map] at h1
    change ((Slist.map fun i => rowDeg M i - 10).sum) ≤ _ at h1
    omega
  -- Every entry in (rows.map (rowDeg M)).take Slist.length is > 10 because Slist has length Slist.length
  -- of elements > 10 and rows is sorted descending!
  have htake_gt10 : ∀ a ∈ (rows.map (rowDeg M)).take Slist.length, 10 < a := by
    -- If some entry at position p < Slist.length had a <= 10, then since descending,
    -- there are at most p < Slist.length entries > 10 in rows, contradicting Slist ⊆ rows!
    intro a ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have hlen_le : Slist.length ≤ (rows.map (rowDeg M)).length := by
      simp only [List.length_map]; exact hSsub.length_le
    have hidx_S : idx < Slist.length := by rw [List.length_take] at hidx; omega
    have hget : ((rows.map (rowDeg M)).take Slist.length)[idx]'hidx = (rows.map (rowDeg M))[idx]'(by omega) :=
      List.getElem_take
    rw [hget]
    by_contra hle10
    have hS_sub_take : Slist ⊆ rows.take idx := by
      intro x hx
      have hx_mem : x ∈ rows := hSsub.subset hx
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx_mem
      have hq_lt : q < idx := by
        by_contra hge
        have hq_ge : idx ≤ q := by omega
        by_cases heq : idx = q
        · subst heq
          have hx10 := hSall _ hx
          simp only [List.getElem_map] at hle10
          omega
        · have hpair := List.pairwise_iff_getElem.mp hRsort idx q (by simp at hlen_le; omega) hq (by omega)
          have hx10 := hSall _ hx
          simp only [List.getElem_map] at hle10
          omega
      have hq_take : q < (rows.take idx).length := by rw [List.length_take]; omega
      have heq_t : (rows.take idx)[q]'hq_take = rows[q]'hq := List.getElem_take
      rw [← heq_t]
      exact List.getElem_mem hq_take
    have hle_len := hSnd.length_le_of_subset hS_sub_take
    rw [List.length_take] at hle_len
    omega
  rw [← hSlen]
  simpa using hfindT_le (rows.map (rowDeg M)) 0 0 Slist.length (by omega)
    (by simp only [List.length_map]; exact hSsub.length_le) htake_gt10 (by simpa using htake_ge)

/-- Build `Feasible B (profileParams A)` for any `K_{4,4}`-free `17 x 17` matrix of weight 182. -/
private theorem matrix_feasible {M : Fin 17 → Fin 17 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 182)
    (hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 17, 9 ≤ colDeg M j)
    {rows cols : List (Fin 17)}
    (hRperm : rows.Perm (List.finRange 17)) (hCperm : cols.Perm (List.finRange 17))
    (hRsort : rows.Pairwise fun a b => rowDeg M b ≤ rowDeg M a) :
    let A := rows.map (rowDeg M)
    let B := cols.map (colDeg M)
    Feasible B (profileParams A).1 (profileParams A).2.1 (profileParams A).2.2 := by
  intro A B
  let H := Finset.univ.filter fun i : Fin 17 => 10 < rowDeg M i
  have hRnd : rows.Nodup := hRperm.nodup_iff.mpr (List.nodup_finRange 17)
  have hCnd : cols.Nodup := hCperm.nodup_iff.mpr (List.nodup_finRange 17)
  have hClen : cols.length = 17 := hCperm.length_eq.trans (List.length_finRange)
  -- Relate countHigh A = H.card and sumHigh A = ∑ i ∈ H, rowDeg M i
  have hcountH : countHigh A = H.card := by
    have haux : ∀ L : List (Fin 17), countHigh (L.map (rowDeg M)) = (L.filter fun i => decide (10 < rowDeg M i)).length := by
      intro L; induction L with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, countHigh, List.filter_cons, ih]
        by_cases h10 : 10 < rowDeg M r <;> simp [h10] <;> omega
    rw [haux rows, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hRnd)]
    apply Nat.le_antisymm
    · exact Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩
    · exact Finset.card_le_card fun i hi =>
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hRperm.mem_iff.mpr (List.mem_finRange i),
          decide_eq_true (Finset.mem_filter.mp hi).2⟩)
  have hsumH : sumHigh A = ∑ i ∈ H, rowDeg M i := by
    have haux : ∀ L : List (Fin 17), sumHigh (L.map (rowDeg M)) =
        (L.map fun i => if 10 < rowDeg M i then rowDeg M i else 0).sum := by
      intro L; induction L with
      | nil => rfl
      | cons r rs ih => simp only [List.map_cons, sumHigh, List.sum_cons, ih]
    rw [haux rows, ← List.sum_toFinset _ hRnd]
    have htoF : rows.toFinset = Finset.univ := by ext i; simp [hRperm.mem_iff]
    rw [htoF, ← Finset.sum_filter]
  -- Define x : List Nat as cols.map (fun j => (H.filter (fun i => M i j = false)).card)
  let xCol (j : Fin 17) : Nat := (H.filter fun i => M i j = false).card
  let x : List Nat := cols.map xCol
  have hholes_eq : 17 * H.card - ∑ i ∈ H, rowDeg M i = ∑ i ∈ H, (17 - rowDeg M i) := by
    have hadd : (∑ i ∈ H, (17 - rowDeg M i)) + (∑ i ∈ H, rowDeg M i) = 17 * H.card := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ H, (17 - rowDeg M i) + rowDeg M i = 17 := fun i _ => by
        have := rowDeg_le M i; omega
      rw [Finset.sum_congr rfl hpt, sum_const_nat, Nat.mul_comm]
    omega
  have hxsum : x.sum = 17 * H.card - ∑ i ∈ H, rowDeg M i := by
    rw [hholes_eq, ← List.sum_toFinset _ hCnd]
    have htoF : cols.toFinset = Finset.univ := by ext j; simp [hCperm.mem_iff]
    rw [htoF]
    simp_rw [xCol, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hcompl : rowDeg M i + (Finset.univ.filter fun j : Fin 17 => M i j = false).card = 17 :=
      filter_true_add_false (fun j : Fin 17 => M i j)
    rw [← Finset.card_filter]
    omega
  refine ⟨by simp [B, hClen], ?_, x, by simp [x, hClen], ?_, ?_, ?_, ?_⟩
  · intro c hc; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact colDeg_le M j
  · intro k hk
    have hkC : k < cols.length := by omega
    have hBk : B.getD k 0 = colDeg M (cols[k]'hkC) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [B, hkC]), List.getElem_map]; rfl
    have hxk : x.getD k 0 = xCol (cols[k]'hkC) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [x, hkC]), List.getElem_map]; rfl
    rw [hBk, hxk]
    simp only [profileParams, hcountH]
    set j := cols[k]'hkC
    have hsplitH : (H.filter fun i => M i j = true).card + xCol j = H.card :=
      filter_subset_true_add_false H (fun i => M i j)
    have hones_le : (H.filter fun i => M i j = true).card ≤ colDeg M j := by
      unfold colDeg
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
    have hzeros_le : xCol j ≤ 17 - colDeg M j := by
      have hsub : H.filter (fun i => M i j = false) ⊆ Finset.univ.filter fun i : Fin 17 => M i j = false :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      have hle : xCol j ≤ (Finset.univ.filter fun i : Fin 17 => M i j = false).card :=
        Finset.card_le_card hsub
      have hcompl : colDeg M j + (Finset.univ.filter fun i : Fin 17 => M i j = false).card = 17 :=
        filter_true_add_false (fun i : Fin 17 => M i j)
      omega
    refine ⟨by omega, fun h10 => high_col_misses_at_least_t hfree hwt hrowMin hcolMin hRperm hRsort h10,
      by omega, hzeros_le⟩
  · simp only [profileParams, hcountH, hsumH]; exact hxsum
  · -- Signed weight bound summed over i ∈ H!
    simp only [profileParams, hcountH, hsumH]
    have hzip : (List.zipWith (fun c xi => (17 - c) * xi) B x).sum =
        ∑ j : Fin 17, (17 - colDeg M j) * xCol j := by
      have hzw : List.zipWith (fun c xi => (17 - c) * xi) B x =
          cols.map fun j => (17 - colDeg M j) * xCol j := by
        simp only [B, x]
        clear hCnd hClen hCperm
        induction cols with
        | nil => rfl
        | cons c cs ih => simp
      rw [hzw, ← List.sum_toFinset _ hCnd]
      have htoF : cols.toFinset = Finset.univ := by ext j; simp [hCperm.mem_iff]
      rw [htoF]
    rw [hzip, hholes_eq]
    have hswap : (∑ j : Fin 17, (17 - colDeg M j) * xCol j) =
        ∑ i ∈ H, ∑ j : Fin 17, if M i j = false then 17 - colDeg M j else 0 := by
      have h1 : ∀ j : Fin 17, (17 - colDeg M j) * xCol j =
          ∑ i ∈ H, if M i j = false then 17 - colDeg M j else 0 := by
        intro j
        rw [← Finset.sum_filter, sum_const_nat, Nat.mul_comm]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    rw [hswap]
    have htot := sum_le_sum_nat fun i (hi : i ∈ H) =>
      high_row_missed_bound hfree hwt hrowMin hcolMin (Finset.mem_filter.mp hi).2
    rw [Finset.sum_add_distrib, sum_const_nat, Nat.mul_comm H.card 6, ← mul_sum_nat] at htot
    exact htot
  · -- Quadruple incidence bound!
    simp only [profileParams, hcountH]
    have hzip : (List.zipWith (fun _ xi => ch4 (H.card - xi)) B x).sum =
        ∑ j : Fin 17, Nat.choose (H.filter fun i => M i j = true).card 4 := by
      have hzw : List.zipWith (fun _ xi => ch4 (H.card - xi)) B x =
          cols.map fun j => ch4 (H.card - xCol j) := by
        simp only [B, x]
        clear hCnd hClen hCperm
        induction cols with
        | nil => rfl
        | cons c cs ih => simp
      rw [hzw, ← List.sum_toFinset _ hCnd]
      have htoF : cols.toFinset = Finset.univ := by ext j; simp [hCperm.mem_iff]
      rw [htoF]
      apply Finset.sum_congr rfl
      intro j _
      rw [ch4_eq]
      have hsplitH : (H.filter fun i => M i j = true).card + xCol j = H.card :=
        filter_subset_true_add_false H (fun i => M i j)
      exact congrArg (fun m => Nat.choose m 4) (by omega)
    rw [hzip, ch4_eq]
    exact quad_incidence_bound hfree H

/-- Core impossibility of weight 182 when `minColDeg >= 10`. -/
private theorem no_weight_182_minCol10 {M : Fin 17 → Fin 17 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 182)
    (hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 17, 10 ≤ colDeg M j) :
    False := by
  let rows := sortDescBy (rowDeg M) (List.finRange 17)
  let cols := sortDescBy (colDeg M) (List.finRange 17)
  have hRperm : rows.Perm (List.finRange 17) := sortDescBy_perm _ _
  have hCperm : cols.Perm (List.finRange 17) := sortDescBy_perm _ _
  have hRsort : rows.Pairwise fun a b => rowDeg M b ≤ rowDeg M a := sortDescBy_pairwise _ _
  have hCsort : cols.Pairwise fun a b => colDeg M b ≤ colDeg M a := sortDescBy_pairwise _ _
  have hRnd : rows.Nodup := hRperm.nodup_iff.mpr (List.nodup_finRange 17)
  have hCnd : cols.Nodup := hCperm.nodup_iff.mpr (List.nodup_finRange 17)
  have hRlen : rows.length = 17 := hRperm.length_eq.trans List.length_finRange
  have hClen : cols.length = 17 := hCperm.length_eq.trans List.length_finRange
  let A := rows.map (rowDeg M)
  let B := cols.map (colDeg M)
  have hAsum : A.sum = 182 := by
    rw [← List.sum_toFinset _ hRnd]
    have : rows.toFinset = Finset.univ := by ext i; simp [hRperm.mem_iff]
    rw [this]; exact hwt
  have hBsum : B.sum = 182 := by
    rw [← List.sum_toFinset _ hCnd]
    have : cols.toFinset = Finset.univ := by ext j; simp [hCperm.mem_iff]
    rw [this]; rw [← rectWeight_eq_sum_colDeg]; exact hwt
  -- Helper: sumTake k (L.map f) = ∑ x ∈ (L.take k).toFinset, f x
  have hsumTake_eq : ∀ (k : Nat) (L : List (Fin 17)) (f : Fin 17 → Nat),
      L.Nodup → sumTake k (L.map f) = ∑ x ∈ (L.take k).toFinset, f x := by
    intro k L f hnd
    have haux : ∀ k (M : List (Fin 17)), sumTake k (M.map f) = ((M.take k).map f).sum := by
      intro k M; induction M generalizing k with
      | nil => cases k <;> rfl
      | cons a as ih =>
        cases k with
        | zero => rfl
        | succ k' => simp [sumTake, ih k']
    rw [haux k L, List.sum_toFinset _ ((List.take_sublist k L).nodup hnd)]
  -- Top-4 bounds
  have hA4 : sumTake 4 A ≤ 54 := by
    rw [hsumTake_eq 4 rows (rowDeg M) hRnd]
    have hcard : (rows.take 4).toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup ((List.take_sublist 4 rows).nodup hRnd), List.length_take, hRlen]; rfl
    simpa using sum_four_rows_le hfree hcard
  have hB4 : sumTake 4 B ≤ 54 := by
    rw [hsumTake_eq 4 cols (colDeg M) hCnd]
    have hcard : (cols.take 4).toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup ((List.take_sublist 4 cols).nodup hCnd), List.length_take, hClen]; rfl
    exact sum_four_rows_le (transpose_free hfree) hcard
  -- Min degree equals last element getD 16 0
  have hmin_getD : ∀ (L : List (Fin 17)) (f : Fin 17 → Nat),
      L.Perm (List.finRange 17) → L.Pairwise (fun a b => f b ≤ f a) →
      ∀ x : Fin 17, (L.map f).getD 16 0 ≤ f x := by
    intro L f hP hS x
    have hlen : L.length = 17 := hP.length_eq.trans List.length_finRange
    have hmem : x ∈ L := hP.mem_iff.mpr (List.mem_finRange x)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    have hget : (L.map f).getD 16 0 = f (L[16]'(by omega)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlen]), List.getElem_map]; rfl
    rw [hget]
    by_cases heq : idx = 16
    · subst heq; exact Nat.le_refl _
    · exact List.pairwise_iff_getElem.mp hS idx 16 hidx (by omega) (by omega)
  -- Top-3 bounds
  have hA3 : (sumTake 3 A - 34) * (B.getD 16 0 - 3) ≤ 42 := by
    rw [hsumTake_eq 3 rows (rowDeg M) hRnd]
    let T3 := (rows.take 3).toFinset
    change (∑ i ∈ T3, rowDeg M i - 34) * (B.getD 16 0 - 3) ≤ 42
    have hT3 : T3.card = 3 := by
      rw [List.toFinset_card_of_nodup ((List.take_sublist 3 rows).nodup hRnd), List.length_take, hRlen]; rfl
    have hge := common3_card_ge M hT3
    let S3 := Finset.univ.filter fun j : Fin 17 => ∀ i ∈ T3, M i j = true
    change ∑ i ∈ T3, rowDeg M i ≤ 34 + S3.card at hge
    have hb3 := common3_bound (delta := B.getD 16 0) hfree hT3 (S := S3)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j _ => hmin_getD cols (colDeg M) hCperm hCsort j)
    have hle : (∑ i ∈ T3, rowDeg M i) - 34 ≤ S3.card := by omega
    have hmul := Nat.mul_le_mul_right (B.getD 16 0 - 3) hle
    omega
  have hB3 : (sumTake 3 B - 34) * (A.getD 16 0 - 3) ≤ 42 := by
    rw [hsumTake_eq 3 cols (colDeg M) hCnd]
    let T3 := (cols.take 3).toFinset
    change (∑ j ∈ T3, colDeg M j - 34) * (A.getD 16 0 - 3) ≤ 42
    have hT3 : T3.card = 3 := by
      rw [List.toFinset_card_of_nodup ((List.take_sublist 3 cols).nodup hCnd), List.length_take, hClen]; rfl
    have hge := common3_card_ge (transpose M) hT3
    let S3 := Finset.univ.filter fun i : Fin 17 => ∀ j ∈ T3, transpose M j i = true
    change ∑ j ∈ T3, colDeg M j ≤ 34 + S3.card at hge
    have hb3 := common3_bound (delta := A.getD 16 0) (transpose_free hfree) hT3 (S := S3)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i _ => hmin_getD rows (rowDeg M) hRperm hRsort i)
    have hle : (∑ j ∈ T3, colDeg M j) - 34 ≤ S3.card := by omega
    have hmul := Nat.mul_le_mul_right (A.getD 16 0 - 3) hle
    omega
  have hfAB := matrix_feasible hfree hwt hrowMin (fun j => by have := hcolMin j; omega) hRperm hCperm hRsort
  have hfBA := matrix_feasible (transpose_free hfree) (by rw [transpose_weight]; exact hwt)
    (fun j => by change 9 ≤ colDeg M j; have := hcolMin j; omega) hrowMin hCperm hRperm hCsort
  exact no_feasible_degree_pair
    (by simp [hRlen]) (by simp [hClen])
    (List.pairwise_map.mpr hRsort) (List.pairwise_map.mpr hCsort)
    (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact hrowMin i)
    (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact rowDeg_le M i)
    hAsum
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hcolMin j)
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact colDeg_le M j)
    hBsum hA4 hB4 hA3 hB3 hfAB hfBA

/-- Main theorem for order 17: `z(16; 4) <= 163 -> z(17; 4) <= 181`. -/
theorem upper181_of_upper163 (h163 : UpperBound 16 4 163) : UpperBound 17 4 181 := by
  have h1617 : RectUpper 16 17 4 173 := upper_16_17_of_163 h163
  rw [← rectUpper_iff_upperBound]
  intro M hfree
  by_contra hgt
  have hge : 182 ≤ rectWeight M := by omega
  obtain ⟨M', hfree', hwt'⟩ := trim_ones hfree hge
  have hrowMin : ∀ i : Fin 17, 9 ≤ rowDeg M' i := fun i =>
    min_rowDeg_of_del hfree' h1617 (Nat.le_of_eq hwt'.symm) i
  have hcolMin : ∀ j : Fin 17, 9 ≤ colDeg M' j := fun j =>
    min_colDeg_of_del hfree' (rectUpper_transpose h1617) (Nat.le_of_eq hwt'.symm) j
  -- Either all columns have degree >= 10, or some column has degree 9 and therefore
  -- by del_row_col_sum from Z(16) <= 163 every row has degree >= 10!
  by_cases hcol10 : ∀ j : Fin 17, 10 ≤ colDeg M' j
  · exact no_weight_182_minCol10 hfree' hwt' hrowMin hcol10
  · have hex9 : ∃ j0 : Fin 17, colDeg M' j0 = 9 := by
      by_contra hno
      exact hcol10 fun j => by
        have h9 := hcolMin j
        by_contra hlt; exact hno ⟨j, by omega⟩
    obtain ⟨j0, hj0⟩ := hex9
    have hrow10 : ∀ i : Fin 17, 10 ≤ rowDeg M' i := by
      intro i
      have hdel := del_row_col_sum hfree' h163 i j0
      omega
    exact no_weight_182_minCol10 (transpose_free hfree') (by rw [transpose_weight]; exact hwt')
      hcolMin hrow10

end Zarankiewicz1617.Order17
