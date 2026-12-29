import Zarankiewicz1617.BitTables

/-!
Pure-kernel completion refutation engine for terminal 11-column projections.
Uses GMP arbitrary-precision bitmasks of size `2^n` (`n = 16` or `n = 17`),
built dynamically via `planeMask` and `unList` (zero hardcoded large hex tables).
-/

namespace Zarankiewicz1617.Complete

open Zarankiewicz1617.BitTables

/-- Precomputed `2^n`-bit plane masks for rows `0 .. n-1` and weight-threshold
masks `weightGe n w` for `w = 0 .. n+1`, computed once per completion check. -/
structure MaskCtx (n : Nat) where
  planes : Array Nat
  wGe    : Array Nat

def mkMaskCtx (n : Nat) : MaskCtx n :=
  { planes := (List.range n).toArray.map (fun r => planeMask n r)
    wGe    := (unList 0 n (n + 1)).toArray }

def MaskCtx.plane (ctx : MaskCtx n) (r : Nat) : Nat :=
  ctx.planes.getD r 0

def MaskCtx.weightRange (ctx : MaskCtx n) (lo hi : Nat) : Nat :=
  if hi < lo then 0
  else ctx.wGe.getD lo 0 ^^^ ctx.wGe.getD (hi + 1) 0

theorem mkMaskCtx_plane_bit (n r v : Nat) (hr : r < n) (hv : v < 2 ^ n) :
    ((mkMaskCtx n).plane r).testBit v = v.testBit r := by
  have hlen : (mkMaskCtx n).planes.size = n := by simp [mkMaskCtx]
  have heq : (mkMaskCtx n).plane r = planeMask n r := by
    unfold MaskCtx.plane
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
    simp [mkMaskCtx]
  rw [heq]
  exact planeMask_bit n r v hr hv

theorem mkMaskCtx_wGe_bit (n w v : Nat) (hw : w ≤ n + 1) (hv : v < 2 ^ n) :
    ((mkMaskCtx n).wGe.getD w 0).testBit v = decide (w ≤ pcK n v) := by
  have hlen : (mkMaskCtx n).wGe.size = n + 2 := by
    simp [mkMaskCtx, unList_length]
  have hw_lt : w < (unList 0 n (n + 1)).length := by
    rw [unList_length 0 n (n + 1)]; omega
  have heq : (mkMaskCtx n).wGe.getD w 0 = (unList 0 n (n + 1)).getD w 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
    simp only [mkMaskCtx, List.getElem_toArray, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_lt]
  rw [heq, unList_bit 0 n (n + 1) w v hw hv, Nat.or_zero]

theorem mkMaskCtx_weightRange_bit (n lo hi v : Nat) (hhi : hi ≤ n) (hv : v < 2 ^ n) :
    ((mkMaskCtx n).weightRange lo hi).testBit v = decide (lo ≤ pcK n v ∧ pcK n v ≤ hi) := by
  unfold MaskCtx.weightRange
  by_cases hlt : hi < lo
  · simp only [hlt, ↓reduceIte, Nat.zero_testBit]
    symm; apply decide_eq_false; omega
  · simp only [hlt, ↓reduceIte, Nat.testBit_xor,
      mkMaskCtx_wGe_bit n lo v (by omega) hv,
      mkMaskCtx_wGe_bit n (hi + 1) v (by omega) hv]
    by_cases h1 : lo ≤ pcK n v <;> by_cases h2 : hi + 1 ≤ pcK n v <;> simp [h1, h2] <;> omega

/-- A column completion refutation certificate. -/
inductive CompTree where
  | impossible
  | cover (quads : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))
          (kids  : List (Nat × CompTree))

/-- Check that a forbidden quad `(a, b, c, r0, r1, r2, r3)` is witnessed by three
distinct existing columns `cols[a], cols[b], cols[c]` all having 1s at four distinct
rows `r0 < r1 < r2 < r3 < n`. -/
def checkQuad (n : Nat) (cols : Array Nat)
    (q : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, r0, r1, r2, r3) := q
  let common := cols.getD a 0 &&& cols.getD b 0 &&& cols.getD c 0
  decide (a < b) && decide (b < c) && decide (c < cols.size) &&
  decide (r0 < r1) && decide (r1 < r2) && decide (r2 < r3) && decide (r3 < n) &&
  common.testBit r0 && common.testBit r1 && common.testBit r2 && common.testBit r3

def banMask (ctx : MaskCtx n) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, _, r0, r1, r2, r3) :: qs =>
    (ctx.plane r0 &&& ctx.plane r1 &&& ctx.plane r2 &&& ctx.plane r3) ||| banMask ctx qs

def survMask : List (Nat × CompTree) → Nat
  | [] => 0
  | (v, _) :: ks => (1 <<< v) ||| survMask ks

def checkComp (n : Nat) (ctx : MaskCtx n) (cols : Array Nat) (rem maxW : Nat) :
    Nat → CompTree → Bool
  | 0, _ => false
  | _ + 1, .impossible =>
    let slots := n - cols.size
    if slots == 0 then decide (0 < rem)
    else decide (maxW * slots < rem)
  | fuel + 1, .cover quads kids =>
    let slots := n - cols.size
    decide (0 < slots) &&
    decide (maxW ≤ n) &&
    let minW := (rem + slots - 1) / slots
    quads.all (checkQuad n cols) &&
    let targetMask := ctx.weightRange minW maxW
    let covered := banMask ctx quads ||| survMask kids
    ((targetMask &&& covered) == targetMask) &&
    kids.all fun (v, sub) =>
      let wv := pcK n v
      checkComp n ctx (cols.push v) (rem - wv) wv fuel sub

/-- Build the 11 marked columns (each an `n`-bit mask with pivot row at bit 0)
from the `n - 1` residual 11-bit zero-masks `rows`. -/
def colMaskOfRows (rows : List Nat) (j : Nat) : Nat :=
  let rec go (bit : Nat) : List Nat → Nat
    | [] => 1
    | y :: ys =>
      let rest := go (bit + 1) ys
      if y.testBit j then rest else rest ||| (1 <<< bit)
  go 1 rows

def colsOfRows (n : Nat) (rows : List Nat) : Array Nat :=
  let _ := n
  (List.range 11).toArray.map (colMaskOfRows rows)

def sumWeights (n : Nat) (cols : Array Nat) : Nat :=
  cols.foldl (fun acc c => acc + pcK n c) 0

def checkTerminalRange (n target : Nat) (terms : Array (List Nat))
    (trees : Array CompTree) (lo len : Nat) : Bool :=
  let ctx := mkMaskCtx n
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      match terms[lo + k]?, trees[k]? with
      | some rows, some tree =>
        let cols := colsOfRows n rows
        let e := sumWeights n cols
        decide (e ≤ target) &&
        checkComp n ctx cols (target - e) n (n + 1) tree &&
        go k
      | _, _ => false
  go len

/-- A column vector `v` (an `n`-bit mask) avoids forming a `K_{4,4}` with `cols`. -/
def ColCompat (n : Nat) (cols : Array Nat) (v : Nat) : Prop :=
  ∀ a b c : Nat, a < b → b < c → c < cols.size →
    pcK n (cols.getD a 0 &&& cols.getD b 0 &&& cols.getD c 0 &&& v) ≤ 3

/-- A completion of `cols` (with `cols.size ≤ n`) by `n - cols.size` remaining columns
of weights `≤ maxW`, sorted nonincreasing in weight, reaching total remaining weight `≥ rem`,
while maintaining `ColCompat` at each added column. -/
def HasCompletion (n : Nat) : Array Nat → Nat → Nat → Prop
  | cols, rem, maxW =>
    ∃ extra : List Nat,
      extra.length = n - cols.size ∧
      (∀ v ∈ extra, v < 2 ^ n) ∧
      (∀ v ∈ extra, pcK n v ≤ maxW) ∧
      (extra.Pairwise fun u v => pcK n v ≤ pcK n u) ∧
      rem ≤ (extra.map (pcK n)).sum ∧
      (∀ k (hk : k < extra.length),
        ColCompat n (cols ++ (extra.take k).toArray) (extra[k]'hk))

def NoCompletion (n target : Nat) (cols : Array Nat) : Prop :=
  ∀ rem, sumWeights n cols + rem = target → ¬ HasCompletion n cols rem n

private theorem pcK_ge_four_of_four_bits (n m r0 r1 r2 r3 : Nat)
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3) (h3n : r3 < n)
    (b0 : m.testBit r0 = true) (b1 : m.testBit r1 = true)
    (b2 : m.testBit r2 = true) (b3 : m.testBit r3 = true) :
    4 ≤ pcK n m := by
  let ind (r k : Nat) : Nat := if r < k then 1 else 0
  have hind_step : ∀ r k, ind r (k + 1) = ind r k + (if k = r then 1 else 0) := by
    intro r k
    unfold ind
    by_cases h1 : k = r
    · subst h1; simp
    · by_cases h2 : r < k
      · have h3 : r < k + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (r < k + 1) := by omega
        simp [h1, h2, h3]
  have hstep : ∀ k, ind r0 k + ind r1 k + ind r2 k + ind r3 k ≤ pcK k m := by
    intro k
    induction k with
    | zero => simp [ind, pcK]
    | succ k ih =>
      rw [hind_step r0 k, hind_step r1 k, hind_step r2 k, hind_step r3 k]
      change _ ≤ pcK k m + (if m.testBit k = true then 1 else 0)
      by_cases h0 : k = r0
      · subst h0
        have n1 : k ≠ r1 := by omega
        have n2 : k ≠ r2 := by omega
        have n3 : k ≠ r3 := by omega
        simp only [↓reduceIte, n1, n2, n3, b0]; omega
      · by_cases h1 : k = r1
        · subst h1
          have n2 : k ≠ r2 := by omega
          have n3 : k ≠ r3 := by omega
          simp only [↓reduceIte, h0, n2, n3, b1]; omega
        · by_cases h2 : k = r2
          · subst h2
            have n3 : k ≠ r3 := by omega
            simp only [↓reduceIte, h0, h1, n3, b2]; omega
          · by_cases h3 : k = r3
            · subst h3
              simp only [↓reduceIte, h0, h1, h2, b3]; omega
            · simp only [h0, h1, h2, h3, ↓reduceIte]
              split <;> omega
  have hn := hstep n
  have e0 : ind r0 n = 1 := by simp [ind, show r0 < n by omega]
  have e1 : ind r1 n = 1 := by simp [ind, show r1 < n by omega]
  have e2 : ind r2 n = 1 := by simp [ind, show r2 < n by omega]
  have e3 : ind r3 n = 1 := by simp [ind, h3n]
  omega

private theorem banMask_false_of_compat {n : Nat} {cols : Array Nat} {v : Nat}
    (hv : v < 2 ^ n) (hcompat : ColCompat n cols v)
    (quads : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (hq : quads.all (checkQuad n cols) = true) :
    (banMask (mkMaskCtx n) quads).testBit v = false := by
  induction quads with
  | nil => exact Nat.zero_testBit v
  | cons q qs ih =>
    rcases q with ⟨a, b, c, r0, r1, r2, r3⟩
    simp only [List.all_cons, Bool.and_eq_true] at hq
    rw [banMask, Nat.testBit_or, ih hq.2, Bool.or_false]
    have hc := hq.1
    simp only [checkQuad, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcs⟩, h01⟩, h12⟩, h23⟩, h3n⟩, b0⟩, b1⟩, b2⟩, b3⟩ := hc
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
      mkMaskCtx_plane_bit n r0 v (by omega) hv,
      mkMaskCtx_plane_bit n r1 v (by omega) hv,
      mkMaskCtx_plane_bit n r2 v (by omega) hv,
      mkMaskCtx_plane_bit n r3 v h3n hv]
    apply Bool.eq_false_iff.mpr
    intro htrue
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := htrue
    have h4 := pcK_ge_four_of_four_bits n
      (cols.getD a 0 &&& cols.getD b 0 &&& cols.getD c 0 &&& v)
      r0 r1 r2 r3 h01 h12 h23 h3n
      (by rw [Nat.testBit_and, b0, v0]; rfl)
      (by rw [Nat.testBit_and, b1, v1]; rfl)
      (by rw [Nat.testBit_and, b2, v2]; rfl)
      (by rw [Nat.testBit_and, b3, v3]; rfl)
    have hle := hcompat a b c hab hbc hcs
    omega

private theorem survMask_mem {kids : List (Nat × CompTree)} {v : Nat}
    (hb : (survMask kids).testBit v = true) :
    ∃ sub, (v, sub) ∈ kids := by
  induction kids with
  | nil => simp [survMask] at hb
  | cons p ks ih =>
    rcases p with ⟨u, sub⟩
    rw [survMask, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
      subst h1
      exact ⟨sub, List.mem_cons_self⟩
    · obtain ⟨s, hs⟩ := ih h2
      exact ⟨s, List.mem_cons_of_mem _ hs⟩

private theorem sum_map_pcK_le (n bound : Nat) (L : List Nat) (h : ∀ u ∈ L, pcK n u ≤ bound) :
    (L.map (pcK n)).sum ≤ L.length * bound := by
  induction L with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h u List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_le_len_mul_head {n : Nat} {v : Nat} {rest : List Nat}
    (hp : (v :: rest).Pairwise fun a b => pcK n b ≤ pcK n a) :
    ((v :: rest).map (pcK n)).sum ≤ (rest.length + 1) * pcK n v := by
  have hrest := sum_map_pcK_le n (pcK n v) rest (List.pairwise_cons.mp hp).1
  simp only [List.map_cons, List.sum_cons]
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem checkComp_sound {n : Nat} {cols : Array Nat} {rem maxW fuel : Nat} {t : CompTree}
    (hok : checkComp n (mkMaskCtx n) cols rem maxW fuel t = true) :
    ¬ HasCompletion n cols rem maxW := by
  induction fuel generalizing cols rem maxW t with
  | zero => simp [checkComp] at hok
  | succ f ih =>
    cases t with
    | impossible =>
      rintro ⟨extra, hlen, _, hmax, _, hsum, _⟩
      simp only [checkComp] at hok
      by_cases hs : (n - cols.size == 0) = true
      · simp only [hs, ↓reduceIte, decide_eq_true_eq] at hok
        have h0 : extra = [] := List.eq_nil_of_length_eq_zero (by
          have := beq_iff_eq.mp hs; omega)
        subst h0; simp at hsum; omega
      · have hs' : (n - cols.size == 0) = false := Bool.eq_false_iff.mpr hs
        simp only [hs', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        have hbound := sum_map_pcK_le n maxW extra hmax
        rw [hlen, Nat.mul_comm] at hbound
        omega
    | cover quads kids =>
      rintro ⟨extra, hlen, hbd, hmax, hpair, hsum, hcompat⟩
      simp only [checkComp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok
      obtain ⟨hslots, hmax_le, hq_ok, hcov, hkids_ok⟩ := hok
      cases extra with
      | nil => simp at hlen; omega
      | cons v rest =>
        have hv_bd : v < 2 ^ n := hbd v List.mem_cons_self
        have hv_le_max : pcK n v ≤ maxW := hmax v List.mem_cons_self
        have hslots_eq : n - cols.size = rest.length + 1 := by simp at hlen; omega
        have hmul_ge : rem ≤ (n - cols.size) * pcK n v := by
          rw [hslots_eq]
          exact Nat.le_trans hsum (sum_le_len_mul_head hpair)
        have hv_ge_min : (rem + (n - cols.size) - 1) / (n - cols.size) ≤ pcK n v := by
          apply Nat.le_of_not_lt
          intro hgt
          have h1 : pcK n v + 1 ≤ (rem + (n - cols.size) - 1) / (n - cols.size) := hgt
          have h2 := Nat.mul_le_mul_left (n - cols.size) h1
          have h3 := Nat.mul_div_le (rem + (n - cols.size) - 1) (n - cols.size)
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
        have hrange : ((mkMaskCtx n).weightRange
            ((rem + (n - cols.size) - 1) / (n - cols.size)) maxW).testBit v = true := by
          rw [mkMaskCtx_weightRange_bit n _ maxW v hmax_le hv_bd]
          exact decide_eq_true ⟨hv_ge_min, hv_le_max⟩
        have hbit := congrArg (fun x => Nat.testBit x v) hcov
        rw [Nat.testBit_and, hrange, Bool.true_and, Nat.testBit_or] at hbit
        have hv_compat : ColCompat n cols v := by
          have h0 := hcompat 0 (by simp)
          simpa using h0
        have hban := banMask_false_of_compat hv_bd hv_compat quads hq_ok
        rw [hban, Bool.false_or] at hbit
        obtain ⟨sub, hmem⟩ := survMask_mem hbit
        have hsub_ok := List.all_eq_true.mp hkids_ok (v, sub) hmem
        dsimp only at hsub_ok
        have hno := ih hsub_ok
        apply hno
        refine ⟨rest, ?_, fun u hu => hbd u (List.mem_cons_of_mem _ hu),
          (List.pairwise_cons.mp hpair).1, (List.pairwise_cons.mp hpair).2, ?_, ?_⟩
        · simp at hlen ⊢; omega
        · simp only [List.map_cons, List.sum_cons] at hsum; omega
        · intro k hk
          have hc := hcompat (k + 1) (by simp; omega)
          have heq : cols ++ ((v :: rest).take (k + 1)).toArray =
              cols.push v ++ (rest.take k).toArray := by
            apply Array.ext'
            simp
          simpa only [heq, List.getElem_cons_succ] using hc

theorem checkTerminalRange_sound {n target : Nat} {terms : Array (List Nat)}
    {trees : Array CompTree} {lo len : Nat}
    (hok : checkTerminalRange n target terms trees lo len = true)
    {i : Nat} (hlo : lo ≤ i) (hhi : i < lo + len) (hi : i < terms.size) :
    NoCompletion n target (colsOfRows n (terms[i]'hi)) := by
  unfold checkTerminalRange at hok
  dsimp only at hok
  have hgo : ∀ k, checkTerminalRange.go n target terms trees lo (mkMaskCtx n) k = true →
      ∀ j, j < k → (hlt : lo + j < terms.size) →
      NoCompletion n target (colsOfRows n (terms[lo + j]'hlt)) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro h j hj hlt
      unfold checkTerminalRange.go at h
      cases ht : terms[lo + k]? with
      | none => rw [ht] at h; simp at h
      | some rows =>
        cases htr : trees[k]? with
        | none => rw [ht, htr] at h; simp at h
        | some tree =>
          rw [ht, htr] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          by_cases heq : j = k
          · subst heq
            have hrows : terms[lo + j]'hlt = rows := by
              rw [Array.getElem?_eq_getElem hlt] at ht
              exact Option.some.inj ht
            rw [hrows]
            intro rem hrem
            have : rem = target - sumWeights n (colsOfRows n rows) := by omega
            subst this
            exact checkComp_sound h.1.2
          · exact ih h.2 j (by omega) hlt
  have hidx : i = lo + (i - lo) := by omega
  have hres := hgo len hok (i - lo) (by omega) (by omega)
  simpa [← hidx] using hres

end Zarankiewicz1617.Complete
