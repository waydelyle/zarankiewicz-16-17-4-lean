import Zarankiewicz1617.LookupCommon
import Zarankiewicz1617.Lookup4
import Zarankiewicz1617.Lookup6
import Zarankiewicz1617.Lookup8

/-!
Pure-kernel 11-column bitmask specifications and verified fast lookup tables.
Every table entry is verified in the Lean kernel against a structural DP
specification whose bitwise semantics are proved by induction on bit width.
-/

namespace Zarankiewicz1617.BitTables

open Zarankiewicz1617.Lookup

/-- Popcount of the lowest `k` bits of `x`. -/
def pcK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => pcK k x + (if x.testBit k then 1 else 0)

/-- Popcount of the lowest 11 bits of `x`. -/
def pc11 (x : Nat) : Nat := pcK 11 x

theorem pcK_le (k x : Nat) : pcK k x ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold pcK
    split <;> omega

theorem pcK_zero (k : Nat) : pcK k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pcK, ih]

theorem pcK_mono_bit (k x y : Nat) (h : ∀ i < k, x.testBit i = true → y.testBit i = true) :
    pcK k x ≤ pcK k y := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    change pcK k x + (if x.testBit k = true then 1 else 0) ≤
           pcK k y + (if y.testBit k = true then 1 else 0)
    cases hx : x.testBit k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> omega
    | true =>
      have hy := h k (Nat.lt_succ_self k) hx
      simp only [hy, ↓reduceIte]
      omega

theorem pcK_congr (k x y : Nat) (h : ∀ i < k, x.testBit i = y.testBit i) :
    pcK k x = pcK k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp [pcK, ih', h k (Nat.lt_succ_self k)]

/-- Structural DP computing the list `[F(k, 0, v), ..., F(k, maxT, v)]`,
where `F(k, t, v)` is the `2^k`-bit mask of `y < 2^k` with `t ≤ pcK k (y ||| v)`. -/
def unList (v : Nat) : Nat → Nat → List Nat
  | 0, maxT => 1 :: List.replicate maxT 0
  | k + 1, maxT =>
    let prev := unList v k maxT
    let sh := 1 <<< k
    if v.testBit k then
      match prev with
      | [] => []
      | p0 :: _ =>
        let rec go1 : List Nat → List Nat
          | [] => []
          | p :: ps => (p ||| (p <<< sh)) :: go1 ps
        (p0 ||| (p0 <<< sh)) :: go1 prev.dropLast
    else
      let rec go0 : List Nat → Nat → List Nat
        | [], _ => []
        | p :: ps, prevT => (p ||| (prevT <<< sh)) :: go0 ps p
      match prev with
      | [] => []
      | p0 :: ps => (p0 ||| (p0 <<< sh)) :: go0 ps p0

def unDP (k t v : Nat) : Nat := (unList v k t).getD t 0

private theorem go1_length (sh : Nat) (l : List Nat) :
    (unList.go1 sh l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [unList.go1, ih]

private theorem go0_length (sh : Nat) (l : List Nat) (prevT : Nat) :
    (unList.go0 sh l prevT).length = l.length := by
  induction l generalizing prevT with
  | nil => rfl
  | cons p ps ih => simp [unList.go0, ih]

theorem unList_length (v k maxT : Nat) :
    (unList v k maxT).length = maxT + 1 := by
  induction k with
  | zero => simp [unList]
  | succ k ih =>
    unfold unList
    split
    · cases hprev : unList v k maxT with
      | nil => simp [hprev] at ih
      | cons p0 ps =>
        simp [go1_length]
        rw [hprev] at ih
        simp at ih
        omega
    · cases hprev : unList v k maxT with
      | nil => simp [hprev] at ih
      | cons p0 ps =>
        simp [go0_length]
        rw [hprev] at ih
        simp at ih
        omega

private theorem go1_getD (sh : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) :
    (unList.go1 sh l).getD i 0 =
      let p := l.getD i 0
      p ||| (p <<< sh) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [unList.go1, List.getD_cons_succ]
      exact ih i (by simp at hi; omega)

private theorem go0_getD (sh : Nat) (l : List Nat) (prevT i : Nat) (hi : i < l.length) :
    (unList.go0 sh l prevT).getD i 0 =
      l.getD i 0 ||| ((prevT :: l).getD i 0 <<< sh) := by
  induction l generalizing prevT i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [unList.go0, List.getD_cons_succ]
      exact ih p i (by simp at hi; omega)

private theorem testBit_shiftLeft_pow (a k y : Nat) :
    (a <<< (1 <<< k)).testBit y = (decide (2 ^ k ≤ y) && a.testBit (y - 2 ^ k)) := by
  rw [Nat.testBit_shiftLeft]
  simp [Nat.shiftLeft_eq]

private theorem testBit_top_of_lt {k y : Nat} (hy : y < 2 ^ (k + 1)) :
    y.testBit k = decide (2 ^ k ≤ y) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hge : 2 ^ k ≤ y
  · have hdiv : y / 2 ^ k = 1 := by
      have hsub : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
      have h1 : y / 2 ^ k = (y - 2 ^ k) / 2 ^ k + 1 := Nat.div_eq_sub_div hpos hge
      rw [h1, Nat.div_eq_of_lt hsub]
    rw [hdiv]
    simp [hge]
  · have hdiv : y / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    simp [hge]

private theorem testBit_sub_two_pow {k y i : Nat} (hge : 2 ^ k ≤ y) (hi : i < k) :
    (y - 2 ^ k).testBit i = y.testBit i := by
  have hy : y = (y - 2 ^ k) + 2 ^ k := by omega
  have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : y / 2 ^ i = (y - 2 ^ k) / 2 ^ i + 2 * 2 ^ (k - i - 1) := by
    calc y / 2 ^ i
        = (y - 2 ^ k + 2 ^ i * (2 * 2 ^ (k - i - 1))) / 2 ^ i := by rw [← hpow, ← hy]
      _ = (y - 2 ^ k) / 2 ^ i + 2 * 2 ^ (k - i - 1) := Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)
  rw [hdiv]
  have hmod : ((y - 2 ^ k) / 2 ^ i + 2 * 2 ^ (k - i - 1)) % 2 = ((y - 2 ^ k) / 2 ^ i) % 2 := by
    omega
  rw [hmod]

private theorem dropLast_getD_eq {l : List Nat} {t : Nat} (ht : t < l.length - 1) :
    l.dropLast.getD t 0 = l.getD t 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  simp [ht]

private theorem unList_bound (v k maxT t : Nat) (ht : t ≤ maxT) :
    (unList v k maxT).getD t 0 < 2 ^ (2 ^ k) := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [unList]
    | succ t =>
      simp only [unList, List.getD_cons_succ]
      have : (List.replicate maxT 0).getD t 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [this]; decide
  | succ k ih =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have hsh_eq : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    have hcombine : ∀ a b : Nat, a < 2 ^ (2 ^ k) → b < 2 ^ (2 ^ k) →
        a ||| (b <<< (1 <<< k)) < 2 ^ (2 ^ (k + 1)) := by
      intro a b ha hb
      rw [hsh_eq]
      have h1 : b <<< (2 ^ k) < 2 ^ (2 ^ (k + 1)) := by
        rw [Nat.shiftLeft_eq, hpow]
        exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      have h2 : a < 2 ^ (2 ^ (k + 1)) := by
        rw [hpow]
        exact Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      exact Nat.or_lt_two_pow h2 h1
    have hlen := unList_length v k maxT
    unfold unList
    split
    · cases hprev : unList v k maxT with
      | nil => simp [hprev] at hlen
      | cons p0 ps =>
        have hp0 : p0 < 2 ^ (2 ^ k) := by
          have := ih 0 (Nat.zero_le _); rw [hprev] at this; exact this
        cases t with
        | zero => exact hcombine p0 p0 hp0 hp0
        | succ t =>
          simp only [List.getD_cons_succ]
          have hpl : (p0 :: ps).length = maxT + 1 := by rw [← hprev]; exact hlen
          have hdl_len : (p0 :: ps).dropLast.length = maxT := by
            rw [List.length_dropLast, hpl]; omega
          rw [go1_getD _ _ t (by omega)]
          rw [dropLast_getD_eq (by rw [hpl]; omega)]
          have ht' : (p0 :: ps).getD t 0 < 2 ^ (2 ^ k) := by
            rw [← hprev]; exact ih t (by omega)
          exact hcombine _ _ ht' ht'
    · cases hprev : unList v k maxT with
      | nil => simp [hprev] at hlen
      | cons p0 ps =>
        have hp0 : p0 < 2 ^ (2 ^ k) := by
          have := ih 0 (Nat.zero_le _); rw [hprev] at this; exact this
        cases t with
        | zero => exact hcombine p0 p0 hp0 hp0
        | succ t =>
          simp only [List.getD_cons_succ]
          have hps_len : ps.length = maxT := by rw [hprev] at hlen; simp at hlen; omega
          rw [go0_getD _ _ _ t (by omega)]
          have ha : ps.getD t 0 < 2 ^ (2 ^ k) := by
            have := ih (t + 1) ht; rw [hprev] at this; exact this
          have hb : (p0 :: ps).getD t 0 < 2 ^ (2 ^ k) := by
            rw [← hprev]; exact ih t (by omega)
          exact hcombine _ _ ha hb

theorem unList_bit (v k maxT t y : Nat) (ht : t ≤ maxT) (hy : y < 2 ^ k) :
    ((unList v k maxT).getD t 0).testBit y = decide (t ≤ pcK k (y ||| v)) := by
  induction k generalizing t y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    cases t with
    | zero => simp [unList, pcK]
    | succ t =>
      simp only [unList, List.getD_cons_succ, pcK]
      have : (List.replicate maxT 0).getD t 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [this]; simp
  | succ k ih =>
    have hlen := unList_length v k maxT
    have htest_lo : ∀ a < 2 ^ (2 ^ k), ∀ z, 2 ^ k ≤ z → a.testBit z = false := by
      intro a ha z hz
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hz))
    have hpc_split : pcK (k + 1) (y ||| v) =
        pcK k ((if 2 ^ k ≤ y then y - 2 ^ k else y) ||| v) +
          (if (y ||| v).testBit k then 1 else 0) := by
      change pcK k (y ||| v) + (if (y ||| v).testBit k = true then 1 else 0) = _
      congr 1
      apply pcK_congr
      intro i hi
      simp only [Nat.testBit_or]
      congr 1
      split
      · rename_i hge
        exact (testBit_sub_two_pow hge hi).symm
      · rfl
    have hbit_y : y.testBit k = decide (2 ^ k ≤ y) := testBit_top_of_lt hy
    rw [hpc_split]
    unfold unList
    split
    · rename_i hv
      have hor_k : (y ||| v).testBit k = true := by rw [Nat.testBit_or, hv, Bool.or_true]
      rw [hor_k]
      simp only [↓reduceIte]
      cases hprev : unList v k maxT with
      | nil => simp [hprev] at hlen
      | cons p0 ps =>
        have hpl : (p0 :: ps).length = maxT + 1 := by rw [← hprev]; exact hlen
        have hdl_len : (p0 :: ps).dropLast.length = maxT := by
          rw [List.length_dropLast, hpl]; omega
        cases t with
        | zero =>
          simp only [List.getD_cons_zero, Nat.testBit_or, testBit_shiftLeft_pow]
          have hp0_bd : p0 < 2 ^ (2 ^ k) := by
            have := unList_bound v k maxT 0 (Nat.zero_le _); rw [hprev] at this; exact this
          by_cases hge : 2 ^ k ≤ y
          · have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
            have h0 := ih 0 (y - 2 ^ k) (Nat.zero_le _) hlt
            rw [hprev] at h0
            simp only [List.getD_cons_zero, Nat.zero_le, decide_true] at h0
            simp [hge, htest_lo p0 hp0_bd y hge, h0]
          · have hlt : y < 2 ^ k := by omega
            have h0 := ih 0 y (Nat.zero_le _) hlt
            rw [hprev] at h0
            simp only [List.getD_cons_zero, Nat.zero_le, decide_true] at h0
            simp [hge, h0]
        | succ t =>
          simp only [List.getD_cons_succ]
          rw [go1_getD _ _ t (by omega), dropLast_getD_eq (by rw [hpl]; omega), ← hprev,
            Nat.testBit_or, testBit_shiftLeft_pow]
          have hbd := unList_bound v k maxT t (by omega)
          by_cases hge : 2 ^ k ≤ y
          · have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
            have hrec := ih t (y - 2 ^ k) (by omega) hlt
            simp only [hge, decide_true, Bool.true_and, htest_lo _ hbd y hge, Bool.false_or, hrec,
              ↓reduceIte]
            by_cases hle : t ≤ pcK k ((y - 2 ^ k) ||| v) <;> simp [hle] <;> omega
          · have hlt : y < 2 ^ k := by omega
            have hrec := ih t y (by omega) hlt
            simp only [hge, decide_false, Bool.false_and, Bool.or_false, hrec, ↓reduceIte]
            by_cases hle : t ≤ pcK k (y ||| v) <;> simp [hle] <;> omega
    · rename_i hv
      have hvf : v.testBit k = false := Bool.eq_false_iff.mpr hv
      have hor_k : (y ||| v).testBit k = decide (2 ^ k ≤ y) := by
        rw [Nat.testBit_or, hvf, Bool.or_false, hbit_y]
      rw [hor_k]
      cases hprev : unList v k maxT with
      | nil => simp [hprev] at hlen
      | cons p0 ps =>
        have hps_len : ps.length = maxT := by rw [hprev] at hlen; simp at hlen; omega
        cases t with
        | zero =>
          simp only [List.getD_cons_zero, Nat.testBit_or, testBit_shiftLeft_pow]
          have hp0_bd : p0 < 2 ^ (2 ^ k) := by
            have := unList_bound v k maxT 0 (Nat.zero_le _); rw [hprev] at this; exact this
          by_cases hge : 2 ^ k ≤ y
          · have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
            have h0 := ih 0 (y - 2 ^ k) (Nat.zero_le _) hlt
            rw [hprev] at h0
            simp only [List.getD_cons_zero, Nat.zero_le, decide_true] at h0
            simp [hge, htest_lo p0 hp0_bd y hge, h0]
          · have hlt : y < 2 ^ k := by omega
            have h0 := ih 0 y (Nat.zero_le _) hlt
            rw [hprev] at h0
            simp only [List.getD_cons_zero, Nat.zero_le, decide_true] at h0
            simp [hge, h0]
        | succ t =>
          simp only [List.getD_cons_succ]
          rw [go0_getD _ _ _ t (by omega), Nat.testBit_or, testBit_shiftLeft_pow]
          have hps_eq : ps.getD t 0 = (unList v k maxT).getD (t + 1) 0 := by rw [hprev]; rfl
          have hprev_eq : (p0 :: ps).getD t 0 = (unList v k maxT).getD t 0 := by rw [hprev]
          rw [hps_eq, hprev_eq]
          have hbd := unList_bound v k maxT (t + 1) ht
          by_cases hge : 2 ^ k ≤ y
          · have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
            have hrec := ih t (y - 2 ^ k) (by omega) hlt
            simp only [hge, decide_true, Bool.true_and, htest_lo _ hbd y hge, Bool.false_or, hrec,
              ↓reduceIte]
            by_cases hle : t ≤ pcK k ((y - 2 ^ k) ||| v) <;> simp [hle] <;> omega
          · have hlt : y < 2 ^ k := by omega
            have hrec := ih (t + 1) y ht hlt
            simp only [hge, decide_false, Bool.false_and, Bool.or_false, hrec, ↓reduceIte]
            simp

theorem unDP_bit (k t v y : Nat) (hy : y < 2 ^ k) :
    (unDP k t v).testBit y = decide (t ≤ pcK k (y ||| v)) :=
  unList_bit v k t t y (Nat.le_refl t) hy

/-- Structural plane mask on `2^k` bits: bit `y` is set iff `y.testBit r = true`. -/
def planeStep (r k : Nat) (acc : Nat) : Nat :=
  if k == r then acc <<< (1 <<< k)
  else acc ||| (acc <<< (1 <<< k))

def planeMaskAux (r : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => planeStep r k (planeMaskAux r k)

def planeMask (n r : Nat) : Nat := planeMaskAux r n

theorem planeMaskAux_lt (r k : Nat) : planeMaskAux r k < 2 ^ (2 ^ k) := by
  induction k with
  | zero => simp [planeMaskAux]
  | succ k ih =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have hsh_eq : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    unfold planeMaskAux planeStep
    have hsh : planeMaskAux r k <<< (1 <<< k) < 2 ^ (2 ^ (k + 1)) := by
      rw [hsh_eq, Nat.shiftLeft_eq, hpow]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
    have hlo : planeMaskAux r k < 2 ^ (2 ^ (k + 1)) := by
      rw [hpow]
      exact Nat.lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    split
    · exact hsh
    · exact Nat.or_lt_two_pow hlo hsh

theorem planeMask_bit (n r y : Nat) (hr : r < n) (hy : y < 2 ^ n) :
    (planeMask n r).testBit y = y.testBit r := by
  unfold planeMask
  induction n generalizing y with
  | zero => omega
  | succ k ih =>
    have hlt_a := planeMaskAux_lt r k
    have hlo_zero : ∀ z, 2 ^ k ≤ z → (planeMaskAux r k).testBit z = false := fun z hz =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by decide) hz))
    have hbit_k : y.testBit k = decide (2 ^ k ≤ y) := testBit_top_of_lt hy
    unfold planeMaskAux planeStep
    by_cases hkr : k = r
    · subst hkr
      simp only [beq_self_eq_true, ↓reduceIte, testBit_shiftLeft_pow, hbit_k]
      by_cases hge : 2 ^ k ≤ y
      · simp only [hge, decide_true, Bool.true_and]
        have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
        have hall : ∀ m z, m ≤ k → z < 2 ^ m → (planeMaskAux k m).testBit z = true := by
          intro m
          induction m with
          | zero =>
            intro z _ hz
            have hz0 : z = 0 := by omega
            subst hz0
            simp [planeMaskAux]
          | succ m ihm =>
            intro z hm hz
            have hne : (m == k) = false := beq_false_of_ne (by omega)
            unfold planeMaskAux planeStep
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_pow]
            by_cases hzm : 2 ^ m ≤ z
            · have hzlt : z - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two] at hz; omega
              simp [hzm, ihm (z - 2 ^ m) (by omega) hzlt]
            · simp [hzm, ihm z (by omega) (by omega)]
        exact hall k (y - 2 ^ k) (Nat.le_refl k) hlt
      · simp [hge]
    · have hne : (k == r) = false := beq_false_of_ne hkr
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_pow]
      have hrk : r < k := by omega
      by_cases hge : 2 ^ k ≤ y
      · have hlt : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hy; omega
        simp only [hge, decide_true, Bool.true_and, hlo_zero y hge, Bool.false_or]
        rw [ih (y - 2 ^ k) hrk hlt, testBit_sub_two_pow hge hrk]
      · simp only [hge, decide_false, Bool.false_and, Bool.or_false]
        exact ih y hrk (by omega)

/-- Verification of all fast lookup tables against structural specs in the Lean kernel. -/
private def checkAllRange (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && checkAllRange k f

private theorem checkAllRange_sound {n : Nat} {f : Nat → Bool}
    (h : checkAllRange n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [checkAllRange, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem nibblePC11_all :
    checkAllRange 2048 (fun x => nibblePC11 x == pc11 x) = true := by decide +kernel

theorem nibblePC11_eq (x : Nat) (hx : x < 2048) : nibblePC11 x = pc11 x :=
  beq_iff_eq.mp (checkAllRange_sound nibblePC11_all x hx)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem plane11Fast_all :
    checkAllRange 11 (fun j => plane11Fast j == planeMask 11 j) = true := by decide +kernel

theorem plane11Fast_eq (j : Nat) (hj : j < 11) : plane11Fast j = planeMask 11 j :=
  beq_iff_eq.mp (checkAllRange_sound plane11Fast_all j hj)

theorem plane11Fast_bit (j y : Nat) (hj : j < 11) (hy : y < 2048) :
    (plane11Fast j).testBit y = y.testBit j := by
  rw [plane11Fast_eq j hj]
  exact planeMask_bit 11 j y hj hy

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem weightGe11Fast_all :
    checkAllRange 13 (fun k => weightGe11Fast k == unDP 11 k 0) = true := by decide +kernel

theorem weightGe11Fast_eq (k : Nat) (hk : k ≤ 12) : weightGe11Fast k = unDP 11 k 0 :=
  beq_iff_eq.mp (checkAllRange_sound weightGe11Fast_all k (by omega))

theorem weightGe11Fast_bit (k y : Nat) (hk : k ≤ 12) (hy : y < 2048) :
    (weightGe11Fast k).testBit y = decide (k ≤ pc11 y) := by
  rw [weightGe11Fast_eq k hk, unDP_bit 11 k 0 y hy, Nat.or_zero]
  rfl

theorem all2048_eq : all2048 = (1 <<< 2048) - 1 := by decide +kernel

set_option exponentiation.threshold 4096 in
theorem all2048_bit (y : Nat) (hy : y < 2048) : all2048.testBit y = true := by
  rw [all2048_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hy

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem lookup4_all :
    checkAllRange 2048 (fun v => lookup4 v == unDP 11 4 v) = true := by decide +kernel

theorem lookup4_bit (v y : Nat) (hv : v < 2048) (hy : y < 2048) :
    (lookup4 v).testBit y = decide (4 ≤ pc11 (y ||| v)) := by
  have heq : lookup4 v = unDP 11 4 v :=
    beq_iff_eq.mp (checkAllRange_sound lookup4_all v hv)
  rw [heq, unDP_bit 11 4 v y hy]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem lookup6_all :
    checkAllRange 2048 (fun v => lookup6 v == unDP 11 6 v) = true := by decide +kernel

theorem lookup6_bit (v y : Nat) (hv : v < 2048) (hy : y < 2048) :
    (lookup6 v).testBit y = decide (6 ≤ pc11 (y ||| v)) := by
  have heq : lookup6 v = unDP 11 6 v :=
    beq_iff_eq.mp (checkAllRange_sound lookup6_all v hv)
  rw [heq, unDP_bit 11 6 v y hy]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem lookup8_all :
    checkAllRange 2048 (fun v => lookup8 v == unDP 11 8 v) = true := by decide +kernel

theorem lookup8_bit (v y : Nat) (hv : v < 2048) (hy : y < 2048) :
    (lookup8 v).testBit y = decide (8 ≤ pc11 (y ||| v)) := by
  have heq : lookup8 v = unDP 11 8 v :=
    beq_iff_eq.mp (checkAllRange_sound lookup8_all v hv)
  rw [heq, unDP_bit 11 8 v y hy]
  rfl

end Zarankiewicz1617.BitTables
