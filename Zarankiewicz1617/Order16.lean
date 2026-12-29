import Zarankiewicz1617.Basic
import Zarankiewicz1617.Projection
import Zarankiewicz1617.Walk16.Root
import Zarankiewicz1617.Comp16.Root

/-!
Pure-kernel proof of `z(16, 16; 4, 4) <= 163` from `z(15, 15; 4, 4) <= 145`.

Uses only:
1. Row/column deletion from `UpperBound 15 4 145` giving `z(15, 16; 4, 4) <= 154`
   and minimum degree `>= 10` at weight 164.
2. Computational Lemma 1 (`n = 16, load >= 100`, 34,212 symmetry cuts, 33 terminals,
   0 completions), showing every neighbor of a degree `>= 11` line has degree 10.
3. A pure arithmetic elimination of all remaining degree profiles `(a, b)` using
   the two-row overlap bound `k <= 9` (`56 * k <= 546`) and three-row overlap
   bound `k <= 5` (`7 * k <= 39`), requiring no load-99 search at all.
-/

namespace Zarankiewicz1617.Order16

open LeapsInBounds.Zarankiewicz
open Zarankiewicz1617.Basic
open Zarankiewicz1617.Projection

/-- Lemma 1 (`n = 16, load >= 100`): in any `K_{4,4}`-free `16 x 16` matrix of weight 164
and minimum degree `>= 10`, any 11 neighbors of a pivot row have degree sum `<= 110`. -/
theorem lemma1_16 {M : Fin 16 → Fin 16 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 164)
    (hrowMin : ∀ i : Fin 16, 10 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 16, 10 ≤ colDeg M j)
    {p : Fin 16} {C0 : Finset (Fin 16)}
    (hC0card : C0.card = 11) (hC0occ : ∀ c ∈ C0, M p c = true) :
    ∑ c ∈ C0, colDeg M c ≤ 110 := by
  by_contra hgt
  exact no_heavy_marked11 (n := 16) (delta := 10) (target := 164) (cfg := cfg16)
    (terms := Case16.terminals) rfl rfl (fun k hk => by change 6 ≤ 11 - k; omega)
    Case16.Walk.walk_complete Case16.Comp.all_terminals_impossible
    hfree hwt hrowMin hcolMin hC0card hC0occ (by change 111 ≤ _; omega)

/-- Every column adjacent to a row of degree `>= 11` has degree exactly 10. -/
theorem neighbor_colDeg_eq_ten {M : Fin 16 → Fin 16 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 164)
    (hrowMin : ∀ i : Fin 16, 10 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 16, 10 ≤ colDeg M j)
    {p c : Fin 16} (hp : 11 ≤ rowDeg M p) (hMpc : M p c = true) :
    colDeg M c = 10 := by
  let Np := Finset.univ.filter fun j : Fin 16 => M p j = true
  have hNp_card : Np.card = rowDeg M p := rfl
  have hc_mem : c ∈ Np := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hMpc⟩
  have herase_card : 10 ≤ (Np.erase c).card := by
    rw [Finset.card_erase_of_mem hc_mem]; omega
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq herase_card
  have hc_not : c ∉ C' := fun h => (Finset.mem_erase.mp (hC'sub h)).1 rfl
  let C0 := insert c C'
  have hC0card : C0.card = 11 := by rw [Finset.card_insert_of_notMem hc_not, hC'card]
  have hC0occ : ∀ j ∈ C0, M p j = true := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hMpc
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hC'sub hj')).2).2
  have hsum := lemma1_16 hfree hwt hrowMin hcolMin hC0card hC0occ
  rw [Finset.sum_insert hc_not] at hsum
  have hC'ge : 100 ≤ ∑ j ∈ C', colDeg M j := by
    calc 100 = C'.card * 10 := by rw [hC'card]
      _ = ∑ _j ∈ C', 10 := (sum_const_nat C' 10).symm
      _ ≤ ∑ j ∈ C', colDeg M j := sum_le_sum_nat fun j _ => hcolMin j
  have hc_ge := hcolMin c
  omega

/-- No row can have degree 14 while all its neighbor columns have degree 10. -/
private theorem no_deg14_row {M : Fin 16 → Fin 16 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hcolMin : ∀ j : Fin 16, 10 ≤ colDeg M j)
    {p : Fin 16} (hp : rowDeg M p = 14)
    (hall10 : ∀ j : Fin 16, M p j = true → colDeg M j = 10) : False := by
  let Np := Finset.univ.filter fun j : Fin 16 => M p j = true
  let R' := Finset.univ.erase p
  have hNp_card : Np.card = 14 := hp
  have hR'_card : R'.card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
  -- Total residual ones in Np = 14 * 9 = 126
  have htot : ∑ r ∈ R', (Np.filter fun j => M r j = true).card = 126 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ Np, (∑ r ∈ R', if M r j = true then 1 else 0) = 9 := by
      intro j hj
      have hMpj : M p j = true := (Finset.mem_filter.mp hj).2
      have hcd := hall10 j hMpj
      rw [colDeg_eq_sum] at hcd
      have hsplit : (∑ r : Fin 16, if M r j = true then 1 else 0) =
          (if M p j = true then 1 else 0) + ∑ r ∈ R', if M r j = true then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      rw [hMpj] at hsplit
      simp only [↓reduceIte] at hsplit
      omega
    rw [Finset.sum_congr rfl hcol, sum_const_nat, hNp_card]
  -- Some residual row r* ∈ R' has >= 9 ones in Np (since 15 * 8 = 120 < 126)
  have hex : ∃ r0 ∈ R', 9 ≤ (Np.filter fun j => M r0 j = true).card := by
    by_contra hno
    have hle8 : ∀ r ∈ R', (Np.filter fun j => M r j = true).card ≤ 8 := by
      intro r hr; by_contra hgt; exact hno ⟨r, hr, by omega⟩
    have hle := sum_le_sum_nat hle8
    rw [sum_const_nat, hR'_card] at hle
    omega
  obtain ⟨r0, hr0, hS9⟩ := hex
  have hr0p : r0 ≠ p := (Finset.mem_erase.mp hr0).1
  let S := Np.filter fun j => M r0 j = true
  let R'' := R'.erase r0
  have hR''_card : R''.card = 14 := by rw [Finset.card_erase_of_mem hr0, hR'_card]
  -- Double count (r' ∈ R'', j ∈ S) with M r' j = true:
  -- By columns: each j ∈ S has colDeg j = 10, ones at p and r0 => 8 ones in R'' => 8 * S.card >= 72
  have hlo : 8 * S.card = ∑ r' ∈ R'', (S.filter fun j => M r' j = true).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ S, (∑ r' ∈ R'', if M r' j = true then 1 else 0) = 8 := by
      intro j hj
      have hjNp : j ∈ Np := (Finset.mem_filter.mp hj).1
      have hMpj : M p j = true := (Finset.mem_filter.mp hjNp).2
      have hMr0j : M r0 j = true := (Finset.mem_filter.mp hj).2
      have hcd := hall10 j hMpj
      rw [colDeg_eq_sum] at hcd
      have h1 : (∑ r : Fin 16, if M r j = true then 1 else 0) =
          (if M p j = true then 1 else 0) + ∑ r ∈ R', if M r j = true then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have h2 : (∑ r ∈ R', if M r j = true then 1 else 0) =
          (if M r0 j = true then 1 else 0) + ∑ r' ∈ R'', if M r' j = true then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ hr0]
      simp only [hMpj, hMr0j, ↓reduceIte] at h1 h2
      omega
    rw [Finset.sum_congr rfl hcol, sum_const_nat, Nat.mul_comm]
  -- By rows: each r' ∈ R'' shares <= 5 cols in S with p and r0 (common3_bound: 7 * k <= 39)
  have hhi : ∑ r' ∈ R'', (S.filter fun j => M r' j = true).card ≤ 70 := by
    have hrow5 : ∀ r' ∈ R'', (S.filter fun j => M r' j = true).card ≤ 5 := by
      intro r' hr'
      have hr'0 : r' ≠ r0 := (Finset.mem_erase.mp hr').1
      have hr'p : r' ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
      let A : Finset (Fin 16) := {p, r0, r'}
      have hAcard : A.card = 3 := by simp [A, hr0p.symm, hr'p.symm, hr'0.symm]
      have h3 := common3_bound (delta := 10) hfree hAcard (S := S.filter fun j => M r' j = true)
        (fun j hj a ha => by
          have ⟨hjS, hMr'j⟩ := Finset.mem_filter.mp hj
          have ⟨hjNp, hMr0j⟩ := Finset.mem_filter.mp hjS
          have hMpj := (Finset.mem_filter.mp hjNp).2
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption)
        (fun j _ => hcolMin j)
      omega
    calc ∑ r' ∈ R'', (S.filter fun j => M r' j = true).card
        ≤ ∑ _r' ∈ R'', 5 := sum_le_sum_nat hrow5
      _ = R''.card * 5 := sum_const_nat R'' 5
      _ = 70 := by rw [hR''_card]
  have hS9' : 9 ≤ S.card := hS9
  omega

private theorem sum_excess_16 {N : Fin 16 → Fin 16 → Bool}
    (hNw : rectWeight N = 164) (hNmin : ∀ i, 10 ≤ rowDeg N i) :
    let H := Finset.univ.filter fun i : Fin 16 => 11 ≤ rowDeg N i
    (∑ i ∈ H, rowDeg N i) = 10 * H.card + 4 ∧ 1 ≤ H.card ∧ H.card ≤ 4 := by
  intro H
  let L := Finset.univ.filter fun i : Fin 16 => ¬ (11 ≤ rowDeg N i)
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  have hunion : H ∪ L = Finset.univ := by
    ext i; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em _)
  have hcards : H.card + L.card = 16 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hL10 : ∀ i ∈ L, rowDeg N i = 10 := by
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := hNmin i
    omega
  have hsplit : 164 = (∑ i ∈ H, rowDeg N i) + L.card * 10 := by
    rw [← hNw]; unfold rectWeight
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_congr rfl hL10, sum_const_nat]
  have hHge : 11 * H.card ≤ ∑ i ∈ H, rowDeg N i := by
    calc 11 * H.card = ∑ _i ∈ H, 11 := by rw [sum_const_nat, Nat.mul_comm]
      _ ≤ ∑ i ∈ H, rowDeg N i := sum_le_sum_nat fun i hi => (Finset.mem_filter.mp hi).2
  have hH1 : 1 ≤ H.card := by
    by_contra h0
    have hcard0 : H.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hsplit
    omega
  refine ⟨by omega, hH1, by omega⟩

private theorem no_weight_164_core {N : Fin 16 → Fin 16 → Bool}
    (hNf : ¬ RectHasAllOnes 4 N) (hNw : rectWeight N = 164)
    (hNrm : ∀ i, 10 ≤ rowDeg N i) (hNcm : ∀ j, 10 ≤ colDeg N j)
    (hH2 : 2 ≤ (Finset.univ.filter fun i : Fin 16 => 11 ≤ rowDeg N i).card)
    (hHK : (Finset.univ.filter fun i : Fin 16 => 11 ≤ rowDeg N i).card ≤
      (Finset.univ.filter fun j : Fin 16 => 11 ≤ colDeg N j).card)
    (hK4 : (Finset.univ.filter fun j : Fin 16 => 11 ≤ colDeg N j).card ≤ 4) : False := by
  let H := Finset.univ.filter fun i : Fin 16 => 11 ≤ rowDeg N i
  let K := Finset.univ.filter fun j : Fin 16 => 11 ≤ colDeg N j
  let C10 := Finset.univ.filter fun j : Fin 16 => ¬ (11 ≤ colDeg N j)
  change 2 ≤ H.card at hH2
  change H.card ≤ K.card at hHK
  change K.card ≤ 4 at hK4
  have hHsum : (∑ i ∈ H, rowDeg N i) = 10 * H.card + 4 := (sum_excess_16 hNw hNrm).1
  have hC10_card : C10.card = 16 - K.card := by
    have hd : Disjoint K C10 := by rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
    have hu : K ∪ C10 = Finset.univ := by
      ext j; simp only [K, C10, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hsum : K.card + C10.card = 16 := by
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    omega
  -- Any two distinct rows r1, r2 ∈ H have rowDeg r1 + rowDeg r2 <= 25 - K.card
  have hpair_sum : ∀ r1 ∈ H, ∀ r2 ∈ H, r1 ≠ r2 →
      rowDeg N r1 + rowDeg N r2 ≤ 25 - K.card := by
    intro r1 hr1 r2 hr2 hne
    let S1 : Finset (Fin 16) := Finset.univ.filter fun j => N r1 j = true
    let S2 : Finset (Fin 16) := Finset.univ.filter fun j => N r2 j = true
    have hS1_sub : S1 ⊆ C10 := by
      intro j hj
      have hM : N r1 j = true := (Finset.mem_filter.mp hj).2
      have h10 := neighbor_colDeg_eq_ten hNf hNw hNrm hNcm (Finset.mem_filter.mp hr1).2 hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hS2_sub : S2 ⊆ C10 := by
      intro j hj
      have hM : N r2 j = true := (Finset.mem_filter.mp hj).2
      have h10 := neighbor_colDeg_eq_ten hNf hNw hNrm hNcm (Finset.mem_filter.mp hr2).2 hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hunion_le : (S1 ∪ S2).card ≤ C10.card :=
      Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
    have hinter_le : (S1 ∩ S2).card ≤ 9 := by
      have hc2 := common2_bound (delta := 10) hNf hne hNcm
      have hsub : S1 ∩ S2 ⊆ Finset.univ.filter fun j : Fin 16 => N r1 j = true ∧ N r2 j = true := by
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have hle := Finset.card_le_card hsub
      omega
    have hie := Finset.card_union_add_card_inter S1 S2
    change S1.card + S2.card ≤ 25 - K.card
    omega
  -- Case split on H.card ∈ {2, 3, 4}
  have hcases : H.card = 2 ∨ H.card = 3 ∨ H.card = 4 := by omega
  rcases hcases with ha2 | ha3 | ha4
  · obtain ⟨r1, r2, hne, hHeq⟩ := Finset.card_eq_two.mp ha2
    have h1 : r1 ∈ H := hHeq ▸ Finset.mem_insert_self r1 {r2}
    have h2 : r2 ∈ H := hHeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r2)
    have hps := hpair_sum r1 h1 r2 h2 hne
    have hsum2 : rowDeg N r1 + rowDeg N r2 = 24 := by
      have := hHsum
      rw [hHeq, Finset.sum_pair hne, ← hHeq, ha2] at this
      omega
    omega
  · obtain ⟨r3, hr3⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have her2 : (H.erase r3).card = 2 := by rw [Finset.card_erase_of_mem hr3, ha3]
    obtain ⟨r1, r2, hne12, heq2⟩ := Finset.card_eq_two.mp her2
    have hm1 := Finset.mem_erase.mp (heq2 ▸ Finset.mem_insert_self r1 {r2})
    have hm2 := Finset.mem_erase.mp (heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r2))
    have hsum_er : rowDeg N r1 + rowDeg N r2 + rowDeg N r3 = 34 := by
      have h1 := Finset.add_sum_erase H (rowDeg N) hr3
      rw [heq2, Finset.sum_pair hne12] at h1
      omega
    have hp12 := hpair_sum r1 hm1.2 r2 hm2.2 hne12
    have hp13 := hpair_sum r1 hm1.2 r3 hr3 hm1.1
    have hp23 := hpair_sum r2 hm2.2 r3 hr3 hm2.1
    omega
  · have hH1 : 1 < H.card := by omega
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp hH1
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    have hps := hpair_sum r1 hr1 r2 hr2 hne
    omega

/-- Pure-arithmetic impossibility of a `K_{4,4}`-free `16 x 16` matrix of weight 164
given `min degree >= 10` and `lemma1_16`. -/
private theorem no_weight_164 {M : Fin 16 → Fin 16 → Bool}
    (hfree : ¬ RectHasAllOnes 4 M) (hwt : rectWeight M = 164)
    (hrowMin : ∀ i : Fin 16, 10 ≤ rowDeg M i) (hcolMin : ∀ j : Fin 16, 10 ≤ colDeg M j) :
    False := by
  let R11 := Finset.univ.filter fun i : Fin 16 => 11 ≤ rowDeg M i
  let C11 := Finset.univ.filter fun j : Fin 16 => 11 ≤ colDeg M j
  have hR := sum_excess_16 hwt hrowMin
  have hC := sum_excess_16 (N := transpose M) (by rw [transpose_weight]; exact hwt) hcolMin
  change (∑ i ∈ R11, rowDeg M i) = 10 * R11.card + 4 ∧ 1 ≤ R11.card ∧ R11.card ≤ 4 at hR
  change (∑ j ∈ C11, colDeg M j) = 10 * C11.card + 4 ∧ 1 ≤ C11.card ∧ C11.card ≤ 4 at hC
  have hR_ne1 : R11.card ≠ 1 := by
    intro h1
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_deg : rowDeg M p = 14 := by
      have := hR.1; rw [hp_eq, Finset.sum_singleton, Finset.card_singleton] at this; omega
    exact no_deg14_row hfree hcolMin hp_deg fun j hj =>
      neighbor_colDeg_eq_ten hfree hwt hrowMin hcolMin (by omega) hj
  have hC_ne1 : C11.card ≠ 1 := by
    intro h1
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_deg : colDeg M q = 14 := by
      have := hC.1; rw [hq_eq, Finset.sum_singleton, Finset.card_singleton] at this; omega
    exact no_deg14_row (transpose_free hfree) hrowMin hq_deg fun i hi =>
      neighbor_colDeg_eq_ten (transpose_free hfree) (by rw [transpose_weight]; exact hwt)
        hcolMin hrowMin (by change 11 ≤ colDeg M q; omega) hi
  by_cases hle : R11.card ≤ C11.card
  · exact no_weight_164_core hfree hwt hrowMin hcolMin
      (by change 2 ≤ R11.card; omega) hle hC.2.2
  · exact no_weight_164_core (transpose_free hfree) (by rw [transpose_weight]; exact hwt)
      hcolMin hrowMin (by change 2 ≤ C11.card; omega) (by change C11.card ≤ R11.card; omega) hR.2.2

/-- Main theorem for order 16: `z(15; 4) <= 145 -> z(16; 4) <= 163`. -/
theorem upper163_of_upper145 (h145 : UpperBound 15 4 145) : UpperBound 16 4 163 := by
  have h1516 : RectUpper 15 16 4 154 := upper_15_16_of_145 h145
  rw [← rectUpper_iff_upperBound]
  intro M hfree
  by_contra hgt
  have hge : 164 ≤ rectWeight M := by omega
  obtain ⟨M', hfree', hwt'⟩ := trim_ones hfree hge
  have hrowMin : ∀ i : Fin 16, 10 ≤ rowDeg M' i := fun i =>
    min_rowDeg_of_del hfree' h1516 (Nat.le_of_eq hwt'.symm) i
  have hcolMin : ∀ j : Fin 16, 10 ≤ colDeg M' j := fun j =>
    min_colDeg_of_del hfree' (rectUpper_transpose h1516) (Nat.le_of_eq hwt'.symm) j
  exact no_weight_164 hfree' hwt' hrowMin hcolMin

end Zarankiewicz1617.Order16
