import Zarankiewicz1617.Basic

/-!
Pure-kernel degree-pair elimination for `z(17, 17; 4, 4) <= 181`.
Eliminates every valid pair `(A, B)` of descending 17-element degree sequences
in `[9, 17]` summing to 182 (WLOG `min(B) >= 10` by transposition and deletion
from `z(16; 4) <= 163`) using:
- Top-4 degree sum bound `<= 54`
- Top-3 intersection bound `(sum[:3] - 34) * (minOther - 3) <= 42`
- High-line missed signed weight `>= 6` and quadruple incidence bound
- One general integer Chvatal cut plus 9 pure-`Nat` Lagrangian dual triples
-/

namespace Zarankiewicz1617.Degrees17

/-- Choose `n` over 4: constant-time table on `0..17`, general formula above. -/
def ch4 : Nat → Nat
  | 0 | 1 | 2 | 3 => 0
  | 4 => 1 | 5 => 5 | 6 => 15 | 7 => 35 | 8 => 70 | 9 => 126
  | 10 => 210 | 11 => 330 | 12 => 495 | 13 => 715 | 14 => 1001
  | 15 => 1365 | 16 => 1820 | 17 => 2380
  | m => m * (m - 1) * (m - 2) * (m - 3) / 24

theorem ch4_eq (m : Nat) : ch4 m = Nat.choose m 4 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
  | m + 18 =>
    simp only [ch4]
    have h := Zarankiewicz1617.Basic.mul24_choose4 (m + 18)
    omega

/-- Choose `n` over 3: constant-time table on `0..17`, general formula above. -/
def ch3 : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56
  | 9 => 84 | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286
  | 14 => 364 | 15 => 455 | 16 => 560 | 17 => 680
  | m => m * (m - 1) * (m - 2) / 6

theorem ch3_eq (m : Nat) : ch3 m = Nat.choose m 3 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
  | m + 18 =>
    simp only [ch3]
    have h := Zarankiewicz1617.Basic.mul6_choose3 (m + 18)
    omega

/-- Convexity lower bound on `ch4`: for all `h` and `x`,
`ch4 h <= ch4 (h - x) + ch3 (h - 1) * x`. -/
theorem ch4_convex_lb (h x : Nat) : ch4 h ≤ ch4 (h - x) + ch3 (h - 1) * x := by
  have hstep : ∀ m, ch4 (m + 1) = ch4 m + ch3 m := by
    intro m
    rw [ch4_eq, ch4_eq, ch3_eq, Nat.choose_succ_succ]
    change m.choose 3 + m.choose 4 = m.choose 4 + m.choose 3
    exact Nat.add_comm _ _
  have hch3_mono : ∀ a b, a ≤ b → ch3 a ≤ ch3 b := by
    intro a b hab
    rw [ch3_eq, ch3_eq]
    have ha := Zarankiewicz1617.Basic.mul6_choose3 a
    have hb := Zarankiewicz1617.Basic.mul6_choose3 b
    have hmul : a * (a - 1) * (a - 2) ≤ b * (b - 1) * (b - 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))
        (Nat.sub_le_sub_right hab 2)
    omega
  induction x with
  | zero => simp
  | succ k ih =>
    by_cases hlt : k < h
    · have heq : h - k = (h - (k + 1)) + 1 := by omega
      rw [heq, hstep] at ih
      have hle : ch3 (h - (k + 1)) ≤ ch3 (h - 1) := hch3_mono _ _ (by omega)
      rw [Nat.mul_succ]
      omega
    · have h0 : h - (k + 1) = 0 := by omega
      have h0' : h - k = 0 := by omega
      rw [h0'] at ih
      rw [h0, Nat.mul_succ]
      omega

/-- Extract `(h, holes, t)` from a descending degree list `A`. -/
def countHigh : List Nat → Nat
  | [] => 0
  | a :: as => (if 10 < a then 1 else 0) + countHigh as

def sumHigh : List Nat → Nat
  | [] => 0
  | a :: as => (if 10 < a then a else 0) + sumHigh as

def findT (acc cnt : Nat) : List Nat → Nat
  | [] => cnt
  | a :: as =>
    if 10 < a then
      let acc' := acc + (a - 10)
      let cnt' := cnt + 1
      if 6 ≤ acc' then cnt' else findT acc' cnt' as
    else cnt

def profileParams (A : List Nat) : Nat × Nat × Nat :=
  let h := countHigh A
  (h, 17 * h - sumHigh A, findT 0 0 A)

/-- Pure-`Nat` feasibility witness for `x : List Nat` against column degrees `B`
and high-row parameters `(h, holes, t)`. -/
def Feasible (B : List Nat) (h holes t : Nat) : Prop :=
  B.length = 17 ∧
  (∀ c ∈ B, c ≤ 17) ∧
  ∃ x : List Nat,
    x.length = 17 ∧
    (∀ i, i < 17 →
      let c := B.getD i 0
      let xi := x.getD i 0
      h - c ≤ xi ∧ (10 < c → t ≤ xi) ∧ xi ≤ h ∧ xi ≤ 17 - c) ∧
    x.sum = holes ∧
    (6 * h + (List.zipWith (fun c xi => (17 - c) * xi) B x).sum ≤ 7 * holes) ∧
    (List.zipWith (fun _ xi => ch4 (h - xi)) B x).sum ≤ 3 * ch4 h

/-- Minimum over `x ∈ [lo, lo + steps - 1]` of
`S * ch4 (h - x) + a * x + b * (h - x) + mu * (17 - c) * x`. -/
def minTermAux (S a b mu c h : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | x, steps + 1 =>
    let v := S * ch4 (h - x) + a * x + b * (h - x) + mu * (17 - c) * x
    match steps with
    | 0 => v
    | k + 1 => min v (minTermAux S a b mu c h (x + 1) (k + 1))

private theorem minTermAux_le (S a b mu c h x steps y : Nat)
    (hsteps : 0 < steps) (hy1 : x ≤ y) (hy2 : y < x + steps) :
    minTermAux S a b mu c h x steps ≤
      S * ch4 (h - y) + a * y + b * (h - y) + mu * (17 - c) * y := by
  induction steps generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have : y = x := by omega
      subst this; exact Nat.le_refl _
    | succ k' =>
      unfold minTermAux
      by_cases hyx : y = x
      · subst hyx; exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih (x + 1) (by omega) (by omega) (by omega))

def colLo (c h t : Nat) : Nat :=
  max (h - c) (if 10 < c then t else 0)

def colHi (c h : Nat) : Nat :=
  min h (17 - c)

/-- Pure-`Nat` Lagrangian dual check for `(S, a, b, mu)` (naive per-element spec). -/
def lagGo (h t S a b mu : Nat) : List Nat → Option Nat
  | [] => some 0
  | c :: cs =>
    let lo := colLo c h t
    let hi := colHi c h
    if hi < lo then none
    else
      match lagGo h t S a b mu cs with
      | none => none
      | some acc => some (minTermAux S a b mu c h lo (hi - lo + 1) + acc)

/-- Run-length compressed evaluation of `lagGo`, ~4x faster in the Lean kernel. -/
def lagGoRun (h t S a b mu : Nat) : List Nat → Nat → Nat → Option Nat
  | [], prev, cnt =>
    let lo := colLo prev h t
    let hi := colHi prev h
    if hi < lo then none
    else some (cnt * minTermAux S a b mu prev h lo (hi - lo + 1))
  | c :: cs, prev, cnt =>
    if c == prev then lagGoRun h t S a b mu cs prev (cnt + 1)
    else
      let lo := colLo prev h t
      let hi := colHi prev h
      if hi < lo then none
      else
        match lagGoRun h t S a b mu cs c 1 with
        | none => none
        | some acc => some (cnt * minTermAux S a b mu prev h lo (hi - lo + 1) + acc)

def lagGoFast (h t S a b mu : Nat) : List Nat → Option Nat
  | [] => some 0
  | c :: cs => lagGoRun h t S a b mu cs c 1

private theorem lagGoRun_eq (h t S a b mu : Nat) (cs : List Nat) (prev cnt : Nat) :
    lagGoRun h t S a b mu cs prev cnt =
      let lo := colLo prev h t
      let hi := colHi prev h
      if hi < lo then none
      else
        match lagGo h t S a b mu cs with
        | none => none
        | some acc => some (cnt * minTermAux S a b mu prev h lo (hi - lo + 1) + acc) := by
  induction cs generalizing prev cnt with
  | nil =>
    unfold lagGoRun lagGo
    dsimp only
    by_cases hlt : colHi prev h < colLo prev h t
    · simp [hlt]
    · simp [hlt]
  | cons c rest ih =>
    unfold lagGoRun
    by_cases hcp : (c == prev) = true
    · have heq : c = prev := beq_iff_eq.mp hcp
      subst heq
      simp only [hcp, ↓reduceIte]
      rw [ih c (cnt + 1)]
      simp only [lagGo]
      by_cases hlt : colHi c h < colLo c h t
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        cases lagGo h t S a b mu rest with
        | none => rfl
        | some acc =>
          dsimp only
          congr 1
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · simp only [hcp, ↓reduceIte]
      by_cases hlt : colHi prev h < colLo prev h t
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [ih c 1]
        simp only [lagGo]
        by_cases hltc : colHi c h < colLo c h t
        · simp [hltc]
        · simp only [hltc, ↓reduceIte]
          cases lagGo h t S a b mu rest with
          | none => rfl
          | some acc => simp [Nat.one_mul]

private theorem lagGoFast_eq (h t S a b mu : Nat) (B : List Nat) :
    lagGoFast h t S a b mu B = lagGo h t S a b mu B := by
  cases B with
  | nil => rfl
  | cons c cs =>
    simp only [lagGoFast, lagGo]
    rw [lagGoRun_eq]
    dsimp only
    by_cases hlt : colHi c h < colLo c h t
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases lagGo h t S a b mu cs with
      | none => rfl
      | some acc => simp [Nat.one_mul]

def lagKills (B : List Nat) (h holes t S a b mu : Nat) : Bool :=
  match lagGoFast h t S a b mu B with
  | none => true
  | some lhs =>
    decide (S * (3 * ch4 h) + (a + 7 * mu) * holes + b * (17 * h) <
      lhs + b * holes + mu * (6 * h))

theorem lagKills_sound {B : List Nat} {h holes t S a b mu : Nat}
    (hok : lagKills B h holes t S a b mu = true) : ¬ Feasible B h holes t := by
  rintro ⟨hBlen, _, x, hxlen, hbounds, hxsum, hsw, hquad⟩
  have hgo : ∀ (Bs xs : List Nat), Bs.length = xs.length →
      (∀ i, i < Bs.length →
        let c := Bs.getD i 0
        let xi := xs.getD i 0
        h - c ≤ xi ∧ (10 < c → t ≤ xi) ∧ xi ≤ h ∧ xi ≤ 17 - c) →
      ∃ lhs, lagGo h t S a b mu Bs = some lhs ∧
        lhs ≤ (List.zipWith (fun c xi =>
          S * ch4 (h - xi) + a * xi + b * (h - xi) + mu * (17 - c) * xi) Bs xs).sum := by
    intro Bs
    induction Bs with
    | nil =>
      intro xs hlen _
      cases xs with
      | nil => exact ⟨0, rfl, Nat.le_refl 0⟩
      | cons _ _ => simp at hlen
    | cons c cs ih =>
      intro xs hlen hb
      cases xs with
      | nil => simp at hlen
      | cons xi xrest =>
        have h0 := hb 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        have hlo : colLo c h t ≤ xi := by
          unfold colLo
          apply Nat.max_le.mpr
          exact ⟨h0.1, by split <;> [exact h0.2.1 ‹_›; exact Nat.zero_le _]⟩
        have hhi : xi ≤ colHi c h := Nat.le_min.mpr ⟨h0.2.2.1, h0.2.2.2⟩
        have hnotlt : ¬ (colHi c h < colLo c h t) := by omega
        have hrest_b : ∀ i, i < cs.length →
            let c' := cs.getD i 0
            let xi' := xrest.getD i 0
            h - c' ≤ xi' ∧ (10 < c' → t ≤ xi') ∧ xi' ≤ h ∧ xi' ≤ 17 - c' := by
          intro i hi
          simpa using hb (i + 1) (by simp; omega)
        obtain ⟨acc, hacc_eq, hacc_le⟩ := ih xrest (by simp at hlen; omega) hrest_b
        refine ⟨minTermAux S a b mu c h (colLo c h t) (colHi c h - colLo c h t + 1) + acc,
          ?_, ?_⟩
        · unfold lagGo
          simp only [hnotlt, ↓reduceIte, hacc_eq]
        · simp only [List.zipWith_cons_cons, List.sum_cons]
          have hterm := minTermAux_le S a b mu c h (colLo c h t)
            (colHi c h - colLo c h t + 1) xi (by omega) hlo (by omega)
          omega
  obtain ⟨lhs, hgo_eq, hlhs_le⟩ := hgo B x (by omega) (by simpa [hBlen] using hbounds)
  unfold lagKills at hok
  rw [lagGoFast_eq, hgo_eq, decide_eq_true_eq] at hok
  have hdecomp : ∀ (Bs xs : List Nat), Bs.length = xs.length →
      (∀ xi ∈ xs, xi ≤ h) →
      (List.zipWith (fun c xi =>
          S * ch4 (h - xi) + a * xi + b * (h - xi) + mu * (17 - c) * xi) Bs xs).sum +
        b * xs.sum =
        S * (List.zipWith (fun _ xi => ch4 (h - xi)) Bs xs).sum +
        a * xs.sum +
        b * (Bs.length * h) +
        mu * (List.zipWith (fun c xi => (17 - c) * xi) Bs xs).sum := by
    intro Bs
    induction Bs with
    | nil => intro xs hlen _; cases xs <;> simp at hlen ⊢
    | cons c cs ih =>
      intro xs hlen hxh
      cases xs with
      | nil => simp at hlen
      | cons xi xrest =>
        have hxih : xi ≤ h := hxh xi List.mem_cons_self
        have hih := ih xrest (by simp at hlen; omega) (fun u hu => hxh u (List.mem_cons_of_mem _ hu))
        simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
        have hbh : b * (h - xi) + b * xi = b * h := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hxih]
        have hlen_mul : b * ((cs.length + 1) * h) = b * (cs.length * h) + b * h := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, hlen_mul]
        omega
  have hx_le_h : ∀ xi ∈ x, xi ≤ h := by
    intro xi hxi
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxi
    have hb := hbounds i (by omega)
    have hget : x.getD i 0 = x[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hb
    exact hb.2.2.1
  have hd := hdecomp B x (by omega) hx_le_h
  rw [hBlen, hxsum] at hd
  have h1 : S * (List.zipWith (fun _ xi => ch4 (h - xi)) B x).sum ≤ S * (3 * ch4 h) :=
    Nat.mul_le_mul_left S hquad
  have h2 : mu * (6 * h + (List.zipWith (fun c xi => (17 - c) * xi) B x).sum) ≤ mu * (7 * holes) :=
    Nat.mul_le_mul_left mu hsw
  rw [Nat.mul_add] at h2
  have h3 : (a + 7 * mu) * holes = a * holes + mu * (7 * holes) := by
    rw [Nat.add_mul, Nat.mul_comm 7 mu, Nat.mul_assoc]
  omega

/-- General integer Chvatal cut for `min(B) >= 10` and `B` descending. -/
def chvatalScan (h t : Nat) : List Nat → Option (Nat × Nat × Nat)
  | [] => some (0, 0, 0)
  | c :: cs =>
    match chvatalScan h t cs with
    | none => none
    | some (nTen, sumLo, baseSw) =>
      if 10 < c then
        let lo := colLo c h t
        let hi := colHi c h
        if hi < lo then none
        else some (nTen, lo + sumLo, (c - 10) * lo + baseSw)
      else
        some (nTen + 1, sumLo, baseSw)

def chvatalKills (B : List Nat) (h holes t : Nat) : Bool :=
  let maxC := B.getD 0 0
  if B.all (fun c => decide (10 ≤ c)) && decide (10 < maxC) && decide (4 ≤ h) then
    match chvatalScan h t B with
    | none => true
    | some (nTen, sumLo, baseSw) =>
      let needSw := 6 * h - baseSw
      let maxEx := maxC - 10
      let kMin := sumLo + (needSw + maxEx - 1) / maxEx
      if holes < kMin then true
      else
        let remTen := holes - kMin
        decide (3 * ch4 h + ch3 (h - 1) * remTen < nTen * ch4 h)
  else false

theorem chvatalKills_sound {B : List Nat} {h holes t : Nat}
    (hsorted : B.Pairwise (· ≥ ·))
    (hok : chvatalKills B h holes t = true) : ¬ Feasible B h holes t := by
  rintro ⟨hBlen, hB17, x, hxlen, hbounds, hxsum, hsw, hquad⟩
  unfold chvatalKills at hok
  dsimp only at hok
  by_cases hcond : (B.all (fun c => decide (10 ≤ c)) && decide (10 < B.getD 0 0) && decide (4 ≤ h)) = true
  · simp only [hcond, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hall10, hmaxC⟩, hh4⟩ := hcond
    have hmax_le : ∀ c ∈ B, c ≤ B.getD 0 0 := by
      cases B with
      | nil => simp at hBlen
      | cons b0 bs =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcm
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp hsorted).1 c hcm
    have hscan : ∀ (Bs xs : List Nat), Bs.length = xs.length →
        (∀ c ∈ Bs, 10 ≤ c ∧ c ≤ B.getD 0 0 ∧ c ≤ 17) →
        (∀ i, i < Bs.length →
          let c := Bs.getD i 0
          let xi := xs.getD i 0
          h - c ≤ xi ∧ (10 < c → t ≤ xi) ∧ xi ≤ h ∧ xi ≤ 17 - c) →
        ∃ nTen sumLo baseSw,
          chvatalScan h t Bs = some (nTen, sumLo, baseSw) ∧
          let kHi := (List.zipWith (fun c xi => if 10 < c then xi else 0) Bs xs).sum
          let kTen := (List.zipWith (fun c xi => if 10 < c then 0 else xi) Bs xs).sum
          let swPos := (List.zipWith (fun c xi => if 10 < c then (c - 10) * xi else 0) Bs xs).sum
          let qTen := (List.zipWith (fun c xi => if 10 < c then 0 else ch4 (h - xi)) Bs xs).sum
          kHi + kTen = xs.sum ∧
          sumLo ≤ kHi ∧
          swPos ≤ baseSw + (B.getD 0 0 - 10) * (kHi - sumLo) ∧
          nTen * ch4 h ≤ qTen + ch3 (h - 1) * kTen ∧
          qTen ≤ (List.zipWith (fun _ xi => ch4 (h - xi)) Bs xs).sum ∧
          swPos + (List.zipWith (fun c xi => (17 - c) * xi) Bs xs).sum = 7 * xs.sum := by
      intro Bs
      induction Bs with
      | nil =>
        intro xs hlen _ _
        cases xs with
        | nil => exact ⟨0, 0, 0, rfl, by simp⟩
        | cons _ _ => simp at hlen
      | cons c cs ih =>
        intro xs hlen hcr hb
        cases xs with
        | nil => simp at hlen
        | cons xi xrest =>
          have ⟨hc_ge10, hc_leMax, hc_le17⟩ := hcr c List.mem_cons_self
          have h0 := hb 0 (by simp)
          simp only [List.getD_cons_zero] at h0
          have hrest_b : ∀ i, i < cs.length →
              let c' := cs.getD i 0
              let xi' := xrest.getD i 0
              h - c' ≤ xi' ∧ (10 < c' → t ≤ xi') ∧ xi' ≤ h ∧ xi' ≤ 17 - c' := by
            intro i hi; simpa using hb (i + 1) (by simp; omega)
          obtain ⟨nTen, sumLo, baseSw, hsc, hk, hsl, hswp, hqten, hqle, hswid⟩ :=
            ih xrest (by simp at hlen; omega) (fun u hu => hcr u (List.mem_cons_of_mem _ hu)) hrest_b
          by_cases hc10 : 10 < c
          · have hlo : colLo c h t ≤ xi := Nat.max_le.mpr ⟨h0.1, by simp [hc10, h0.2.1 hc10]⟩
            have hhi : xi ≤ colHi c h := Nat.le_min.mpr ⟨h0.2.2.1, h0.2.2.2⟩
            have hnotlt : ¬ (colHi c h < colLo c h t) := by omega
            refine ⟨nTen, colLo c h t + sumLo, (c - 10) * colLo c h t + baseSw, ?_, ?_⟩
            · unfold chvatalScan; simp only [hsc, hc10, hnotlt, ↓reduceIte]
            · simp only [List.zipWith_cons_cons, List.sum_cons, hc10, ↓reduceIte, Nat.zero_add]
              have hstep_sw : (c - 10) * xi ≤ (c - 10) * colLo c h t + (B.getD 0 0 - 10) * (xi - colLo c h t) := by
                have hdiff : xi = colLo c h t + (xi - colLo c h t) := by omega
                have h1 : (c - 10) * xi = (c - 10) * colLo c h t + (c - 10) * (xi - colLo c h t) := by
                  rw [← Nat.mul_add, ← hdiff]
                have h2 : (c - 10) * (xi - colLo c h t) ≤ (B.getD 0 0 - 10) * (xi - colLo c h t) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              have hsub_add : (xi + (List.zipWith (fun c xi => if 10 < c then xi else 0) cs xrest).sum) -
                  (colLo c h t + sumLo) =
                  (xi - colLo c h t) +
                  ((List.zipWith (fun c xi => if 10 < c then xi else 0) cs xrest).sum - sumLo) := by omega
              have hsw_c : (c - 10) * xi + (17 - c) * xi = 7 * xi := by
                have : (c - 10) + (17 - c) = 7 := by omega
                rw [← Nat.add_mul, this]
              refine ⟨by omega, by omega, ?_, by omega, by omega, ?_⟩
              · rw [hsub_add, Nat.mul_add]; omega
              · rw [Nat.mul_add]; omega
          · have hc_eq10 : c = 10 := by omega
            refine ⟨nTen + 1, sumLo, baseSw, ?_, ?_⟩
            · unfold chvatalScan; simp only [hsc, hc10, ↓reduceIte]
            · simp only [List.zipWith_cons_cons, List.sum_cons, hc10, ↓reduceIte, Nat.zero_add]
              have hconv := ch4_convex_lb h xi
              have hsw_c : (17 - c) * xi = 7 * xi := by rw [hc_eq10]
              refine ⟨by omega, by omega, by omega, ?_, by omega, ?_⟩
              · rw [Nat.succ_mul, Nat.mul_add]; omega
              · rw [Nat.mul_add]; omega
    obtain ⟨nTen, sumLo, baseSw, hsc, hk, hsl, hswp, hqten, hqle, hswid⟩ :=
      hscan B x (by omega) (fun c hc => ⟨hall10 c hc, hmax_le c hc, hB17 c hc⟩)
        (by simpa [hBlen] using hbounds)
    rw [hsc] at hok
    dsimp only at hok
    rw [hxsum] at hk hswid
    have hsw_ge : 6 * h ≤ (List.zipWith (fun c xi => if 10 < c then (c - 10) * xi else 0) B x).sum := by
      omega
    have hmaxEx : 0 < B.getD 0 0 - 10 := by omega
    have hkHi_ge : sumLo + ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) / (B.getD 0 0 - 10) ≤
        (List.zipWith (fun c xi => if 10 < c then xi else 0) B x).sum := by
      have hmul : 6 * h - baseSw ≤ (B.getD 0 0 - 10) *
          ((List.zipWith (fun c xi => if 10 < c then xi else 0) B x).sum - sumLo) := by omega
      have hdiv : ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) / (B.getD 0 0 - 10) ≤
          (List.zipWith (fun c xi => if 10 < c then xi else 0) B x).sum - sumLo := by
        apply Nat.le_of_not_lt; intro hgt
        have h1 : ((List.zipWith (fun c xi => if 10 < c then xi else 0) B x).sum - sumLo) + 1 ≤
            ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) / (B.getD 0 0 - 10) := hgt
        have h2 := Nat.mul_le_mul_left (B.getD 0 0 - 10) h1
        have h3 := Nat.mul_div_le ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) (B.getD 0 0 - 10)
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      omega
    split at hok
    · omega
    · rw [decide_eq_true_eq] at hok
      have hkTen_le : (List.zipWith (fun c xi => if 10 < c then 0 else xi) B x).sum ≤
          holes - (sumLo + ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) / (B.getD 0 0 - 10)) := by
        omega
      have hch_mul : ch3 (h - 1) * (List.zipWith (fun c xi => if 10 < c then 0 else xi) B x).sum ≤
          ch3 (h - 1) * (holes - (sumLo + ((6 * h - baseSw) + (B.getD 0 0 - 10) - 1) / (B.getD 0 0 - 10))) :=
        Nat.mul_le_mul_left _ hkTen_le
      omega
  · simp only [hcond, ↓reduceIte] at hok
    contradiction

/-- Minimal 9 pure-`Nat` Lagrangian dual quadruples `(S, a, b, mu)` ordered by kill count. -/
def dualQuads : List (Nat × Nat × Nat × Nat) :=
  [(1, 0, 18, 4), (0, 0, 7, 1), (1, 0, 108, 20), (3, 0, 16, 4), (1, 0, 17, 3),
   (1, 0, 50, 10), (0, 0, 6, 1), (1, 0, 6, 1), (1, 1, 0, 0)]

def oneDirKilled (B : List Nat) (h holes t : Nat) : Bool :=
  chvatalKills B h holes t ||
  dualQuads.any fun (S, a, b, mu) => lagKills B h holes t S a b mu

theorem oneDirKilled_sound {B : List Nat} {h holes t : Nat}
    (hsorted : B.Pairwise (· ≥ ·))
    (hok : oneDirKilled B h holes t = true) : ¬ Feasible B h holes t := by
  unfold oneDirKilled at hok
  rw [Bool.or_eq_true] at hok
  rcases hok with hch | hlag
  · exact chvatalKills_sound hsorted hch
  · rw [List.any_eq_true] at hlag
    obtain ⟨⟨S, a, b, mu⟩, _, hkl⟩ := hlag
    exact lagKills_sound hkl

/-- Structurally recursive loop helper for `genProfiles` so the Lean kernel reduces it directly. -/
def genProfilesLoop (base extra : Nat) (sub : Nat → Nat → List (List Nat)) :
    Nat → Nat → List (List Nat)
  | _, 0 => []
  | a, s + 1 =>
    (sub (extra - a) a).map (fun rest => (base + a) :: rest) ++
    genProfilesLoop base extra sub (a + 1) s

/-- Structurally recursive generator of all nonincreasing lists of length `slots`
with entries in `[base, base + ceiling]` and sum `base * slots + extra`. -/
def genProfiles (base : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, extra, _ => if extra == 0 then [[]] else []
  | slots + 1, extra, ceiling =>
    let hi := min ceiling extra
    let lo := (extra + slots) / (slots + 1)
    if hi < lo then []
    else genProfilesLoop base extra (genProfiles base slots) lo (hi - lo + 1)

private theorem genProfilesLoop_mem (base extra : Nat) (sub : Nat → Nat → List (List Nat))
    (lo steps a : Nat) (xs : List Nat) (h1 : lo ≤ a) (h2 : a < lo + steps)
    (hxs : xs ∈ sub (extra - a) a) :
    (base + a) :: xs ∈ genProfilesLoop base extra sub lo steps := by
  induction steps generalizing lo with
  | zero => omega
  | succ s ih =>
    unfold genProfilesLoop
    by_cases heq : a = lo
    · subst heq
      exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, hxs, rfl⟩)
    · exact List.mem_append_right _ (ih (lo + 1) (by omega) (by omega))

theorem genProfiles_complete (base slots extra ceiling : Nat) (L : List Nat)
    (hlen : L.length = slots)
    (hsorted : L.Pairwise (· ≥ ·))
    (hlo : ∀ x ∈ L, base ≤ x)
    (hhi : ∀ x ∈ L, x ≤ base + ceiling)
    (hsum : L.sum = base * slots + extra) :
    L ∈ genProfiles base slots extra ceiling := by
  induction slots generalizing extra ceiling L with
  | zero =>
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have hex0 : extra = 0 := by simp at hsum; omega
    subst hex0
    simp [genProfiles]
  | succ slots ih =>
    cases L with
    | nil => simp at hlen
    | cons x xs =>
      have hx_ge : base ≤ x := hlo x List.mem_cons_self
      have hx_le : x ≤ base + ceiling := hhi x List.mem_cons_self
      have hxs_len : xs.length = slots := by simp at hlen; omega
      have hxs_sorted : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsorted).2
      have hxs_le_x : ∀ y ∈ xs, y ≤ x := (List.pairwise_cons.mp hsorted).1
      have hxs_ge : ∀ y ∈ xs, base ≤ y := fun y hy => hlo y (List.mem_cons_of_mem _ hy)
      have hxs_sum_lo : base * slots ≤ xs.sum := by
        have haux : ∀ (M : List Nat), (∀ y ∈ M, base ≤ y) → base * M.length ≤ M.sum := by
          intro M hM
          induction M with
          | nil => simp
          | cons u us ihm =>
            simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
            have h1 := hM u List.mem_cons_self
            have h2 := ihm (fun z hz => hM z (List.mem_cons_of_mem _ hz))
            omega
        rw [← hxs_len]; exact haux xs hxs_ge
      have hxs_sum_hi : xs.sum ≤ x * slots := by
        have haux : ∀ (M : List Nat), (∀ y ∈ M, y ≤ x) → M.sum ≤ x * M.length := by
          intro M hM
          induction M with
          | nil => simp
          | cons u us ihm =>
            simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
            have h1 := hM u List.mem_cons_self
            have h2 := ihm (fun z hz => hM z (List.mem_cons_of_mem _ hz))
            omega
        rw [← hxs_len]; exact haux xs hxs_le_x
      let a := x - base
      have hax : x = base + a := by omega
      have ha_le_ceil : a ≤ ceiling := by omega
      have ha_le_extra : a ≤ extra := by
        simp only [List.sum_cons, Nat.mul_succ] at hsum; omega
      have ha_ge_lo : (extra + slots) / (slots + 1) ≤ a := by
        apply Nat.le_of_not_lt; intro hgt
        have hlt1 : a + 1 ≤ (extra + slots) / (slots + 1) := hgt
        have hlt2 := Nat.mul_le_mul_left (slots + 1) hlt1
        have hlt3 := Nat.mul_div_le (extra + slots) (slots + 1)
        simp only [List.sum_cons, Nat.mul_succ] at hsum
        have h1 : base * slots + base + extra = x + xs.sum := by omega
        have h2 : x + xs.sum ≤ x * (slots + 1) := by rw [Nat.mul_succ]; omega
        have h3 : x * (slots + 1) = base * (slots + 1) + a * (slots + 1) := by
          rw [hax, Nat.add_mul]
        have h4 : base * (slots + 1) = base * slots + base := Nat.mul_succ base slots
        have h5 : (slots + 1) * a = a * (slots + 1) := Nat.mul_comm (slots + 1) a
        rw [Nat.mul_add, Nat.mul_one] at hlt2
        omega
      have hnotlt : ¬ (min ceiling extra < (extra + slots) / (slots + 1)) := by omega
      have hxs_mem : xs ∈ genProfiles base slots (extra - a) a := by
        apply ih (extra - a) a xs hxs_len hxs_sorted hxs_ge
          (fun y hy => by have := hxs_le_x y hy; omega)
        simp only [List.sum_cons, Nat.mul_succ] at hsum
        omega
      unfold genProfiles
      simp only [hnotlt, ↓reduceIte]
      rw [hax]
      exact genProfilesLoop_mem base extra (genProfiles base slots) _ _ a xs
        ha_ge_lo (by omega) hxs_mem

def sumTake (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => match k with | 0 => 0 | k' + 1 => x + sumTake k' xs

/-- Group `A` profiles by `profileParams A = (h, holes, t)` so `oneDirKilled B` is
evaluated at most once per `(B, hA, holesA, tA)`. -/
def insertGroup (p : Nat × Nat × Nat) (entry : List Nat × Nat × Nat) :
    List ((Nat × Nat × Nat) × List (List Nat × Nat × Nat)) →
    List ((Nat × Nat × Nat) × List (List Nat × Nat × Nat))
  | [] => [(p, [entry])]
  | (q, es) :: rest =>
    if p == q then (q, entry :: es) :: rest
    else (q, es) :: insertGroup p entry rest

def groupByParams : List (List Nat) → List ((Nat × Nat × Nat) × List (List Nat × Nat × Nat))
  | [] => []
  | A :: rest => insertGroup (profileParams A) (A, sumTake 3 A, A.getD 16 0) (groupByParams rest)

private theorem insertGroup_mem_old {p : Nat × Nat × Nat} {entry : List Nat × Nat × Nat}
    {gs : List ((Nat × Nat × Nat) × List (List Nat × Nat × Nat))}
    {q : Nat × Nat × Nat} {e : List Nat × Nat × Nat}
    (h : ∃ es, (q, es) ∈ gs ∧ e ∈ es) :
    ∃ es', (q, es') ∈ insertGroup p entry gs ∧ e ∈ es' := by
  induction gs with
  | nil => rcases h with ⟨_, hm, _⟩; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨r, es0⟩
    rcases h with ⟨es, hmem, he⟩
    unfold insertGroup
    by_cases hp : (p == r) = true
    · have hpr : p = r := beq_iff_eq.mp hp
      simp only [hp, ↓reduceIte]
      rcases List.mem_cons.mp hmem with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact ⟨entry :: es, List.mem_cons_self, List.mem_cons_of_mem _ he⟩
      · exact ⟨es, List.mem_cons_of_mem _ h2, he⟩
    · simp only [hp, ↓reduceIte]
      rcases List.mem_cons.mp hmem with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact ⟨es, List.mem_cons_self, he⟩
      · obtain ⟨es', h1', h2'⟩ := ih ⟨es, h2, he⟩
        exact ⟨es', List.mem_cons_of_mem _ h1', h2'⟩

private theorem insertGroup_mem_new (p : Nat × Nat × Nat) (entry : List Nat × Nat × Nat)
    (gs : List ((Nat × Nat × Nat) × List (List Nat × Nat × Nat))) :
    ∃ es', (p, es') ∈ insertGroup p entry gs ∧ entry ∈ es' := by
  induction gs with
  | nil => exact ⟨[entry], List.mem_cons_self, List.mem_cons_self⟩
  | cons hd rest ih =>
    rcases hd with ⟨r, es0⟩
    unfold insertGroup
    by_cases hp : (p == r) = true
    · have hpr : p = r := beq_iff_eq.mp hp
      subst hpr
      simp only [hp, ↓reduceIte]
      exact ⟨entry :: es0, List.mem_cons_self, List.mem_cons_self⟩
    · simp only [hp, ↓reduceIte]
      obtain ⟨es', h1, h2⟩ := ih
      exact ⟨es', List.mem_cons_of_mem _ h1, h2⟩

private theorem groupByParams_mem {As : List (List Nat)} {A : List Nat} (hA : A ∈ As) :
    ∃ es, (profileParams A, es) ∈ groupByParams As ∧ (A, sumTake 3 A, A.getD 16 0) ∈ es := by
  induction As with
  | nil => cases hA
  | cons x xs ih =>
    unfold groupByParams
    rcases List.mem_cons.mp hA with rfl | hmem
    · exact insertGroup_mem_new _ _ _
    · exact insertGroup_mem_old (ih hmem)

def p10DataLit : List (List Nat × Nat × Nat × (Nat × Nat × Nat)) := [
  ([11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10], 33, 10, (12, 72, 6)),
  ([12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10], 34, 10, (11, 65, 5)),
  ([12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10], 35, 10, (10, 58, 4)),
  ([12, 12, 12, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (9, 51, 3)),
  ([12, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (8, 44, 3)),
  ([12, 12, 12, 12, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (7, 37, 3)),
  ([12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (6, 30, 3)),
  ([13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10], 35, 10, (10, 58, 4)),
  ([13, 12, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (9, 51, 3)),
  ([13, 12, 12, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (8, 44, 3)),
  ([13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (7, 37, 3)),
  ([13, 12, 12, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (6, 30, 3)),
  ([13, 13, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (8, 44, 2)),
  ([13, 13, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (7, 37, 2)),
  ([13, 13, 12, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (6, 30, 2)),
  ([13, 13, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (5, 23, 2)),
  ([13, 13, 13, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 2)),
  ([13, 13, 13, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (5, 23, 2)),
  ([13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (4, 16, 2)),
  ([14, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10], 36, 10, (9, 51, 3)),
  ([14, 12, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (8, 44, 2)),
  ([14, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (7, 37, 2)),
  ([14, 12, 12, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (6, 30, 2)),
  ([14, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (5, 23, 2)),
  ([14, 13, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (7, 37, 2)),
  ([14, 13, 12, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 2)),
  ([14, 13, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (5, 23, 2)),
  ([14, 13, 13, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 2)),
  ([14, 13, 13, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (4, 16, 2)),
  ([14, 14, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 2)),
  ([14, 14, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 2)),
  ([14, 14, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (4, 16, 2)),
  ([14, 14, 13, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 2)),
  ([14, 14, 14, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 2)),
  ([15, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10], 37, 10, (8, 44, 2)),
  ([15, 12, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (7, 37, 2)),
  ([15, 12, 12, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 2)),
  ([15, 12, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (5, 23, 2)),
  ([15, 13, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 2)),
  ([15, 13, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 2)),
  ([15, 13, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (4, 16, 2)),
  ([15, 13, 13, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 2)),
  ([15, 14, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 2)),
  ([15, 14, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 2)),
  ([15, 14, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 2)),
  ([15, 15, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 2)),
  ([15, 15, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 2)),
  ([16, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 38, 10, (7, 37, 1)),
  ([16, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 1)),
  ([16, 12, 12, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 1)),
  ([16, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (4, 16, 1)),
  ([16, 13, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 1)),
  ([16, 13, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 1)),
  ([16, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 1)),
  ([16, 14, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 1)),
  ([16, 14, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 1)),
  ([16, 15, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 1)),
  ([16, 16, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (2, 2, 1)),
  ([17, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 39, 10, (6, 30, 1)),
  ([17, 12, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 40, 10, (5, 23, 1)),
  ([17, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 1)),
  ([17, 13, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 41, 10, (4, 16, 1)),
  ([17, 13, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 1)),
  ([17, 14, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (3, 9, 1)),
  ([17, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], 42, 10, (2, 2, 1))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem p10Data_eq :
    ((genProfiles 10 17 12 7).filter fun B => decide (sumTake 4 B ≤ 54)).map
      (fun B => (B, sumTake 3 B, B.getD 16 0, profileParams B)) = p10DataLit := by
  decide +kernel

def checkAllPairs17 : Bool :=
  let P9 := (genProfiles 9 17 29 8).filter fun A => decide (sumTake 4 A ≤ 54)
  let A_groups := groupByParams P9
  A_groups.all fun ((hA, holesA, tA), es) =>
    p10DataLit.all fun (B, s3B, mB, (hB, holesB, tB)) =>
      let hasCand := es.any fun (_, s3A, mA) =>
        !(42 < (s3A - 34) * (mB - 3) || 42 < (s3B - 34) * (mA - 3))
      if !hasCand then true
      else if oneDirKilled B hA holesA tA then true
      else es.all fun (A, s3A, mA) =>
        if 42 < (s3A - 34) * (mB - 3) || 42 < (s3B - 34) * (mA - 3) then true
        else oneDirKilled A hB holesB tB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem all_pairs17_impossible : checkAllPairs17 = true := by decide +kernel

/-- Master degree-elimination theorem for `n = 17, weight = 182`. -/
theorem no_feasible_degree_pair
    {A B : List Nat}
    (hAlen : A.length = 17) (hBlen : B.length = 17)
    (hAsort : A.Pairwise (· ≥ ·)) (hBsort : B.Pairwise (· ≥ ·))
    (hAlo : ∀ a ∈ A, 9 ≤ a) (hAhi : ∀ a ∈ A, a ≤ 17) (hAsum : A.sum = 182)
    (hBlo : ∀ b ∈ B, 10 ≤ b) (hBhi : ∀ b ∈ B, b ≤ 17) (hBsum : B.sum = 182)
    (hA4 : sumTake 4 A ≤ 54) (hB4 : sumTake 4 B ≤ 54)
    (hA3 : (sumTake 3 A - 34) * (B.getD 16 0 - 3) ≤ 42)
    (hB3 : (sumTake 3 B - 34) * (A.getD 16 0 - 3) ≤ 42)
    (hfAB : Feasible B (profileParams A).1 (profileParams A).2.1 (profileParams A).2.2)
    (hfBA : Feasible A (profileParams B).1 (profileParams B).2.1 (profileParams B).2.2) :
    False := by
  have hAmem : A ∈ (genProfiles 9 17 29 8).filter fun X => decide (sumTake 4 X ≤ 54) :=
    List.mem_filter.mpr ⟨genProfiles_complete 9 17 29 8 A hAlen hAsort hAlo hAhi (by omega),
      decide_eq_true hA4⟩
  have hBmem : B ∈ (genProfiles 10 17 12 7).filter fun X => decide (sumTake 4 X ≤ 54) :=
    List.mem_filter.mpr ⟨genProfiles_complete 10 17 12 7 B hBlen hBsort hBlo hBhi (by omega),
      decide_eq_true hB4⟩
  have hBdata : (B, sumTake 3 B, B.getD 16 0, profileParams B) ∈ p10DataLit := by
    rw [← p10Data_eq]
    exact List.mem_map.mpr ⟨B, hBmem, rfl⟩
  obtain ⟨es, hGrpMem, hEntryMem⟩ := groupByParams_mem hAmem
  have hall := all_pairs17_impossible
  unfold checkAllPairs17 at hall
  have hG := List.all_eq_true.mp hall (profileParams A, es) hGrpMem
  have hB := List.all_eq_true.mp hG (B, sumTake 3 B, B.getD 16 0, profileParams B) hBdata
  dsimp only at hB
  have hcond : (decide (42 < (sumTake 3 A - 34) * (B.getD 16 0 - 3)) ||
      decide (42 < (sumTake 3 B - 34) * (A.getD 16 0 - 3))) = false := by
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  have hHasCand : (es.any fun (_, s3A, mA) =>
      !(42 < (s3A - 34) * (B.getD 16 0 - 3) ||
        42 < (sumTake 3 B - 34) * (mA - 3))) = true :=
    List.any_eq_true.mpr ⟨(A, sumTake 3 A, A.getD 16 0), hEntryMem, by
      dsimp only; rw [hcond]; rfl⟩
  rw [hHasCand] at hB
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB
  by_cases hkillB : oneDirKilled B (profileParams A).1 (profileParams A).2.1 (profileParams A).2.2 = true
  · exact oneDirKilled_sound hBsort hkillB hfAB
  · have hkillBf : oneDirKilled B (countHigh A) (17 * countHigh A - sumHigh A) (findT 0 0 A) = false :=
      Bool.eq_false_iff.mpr hkillB
    rw [hkillBf] at hB
    simp only [Bool.false_eq_true, ↓reduceIte] at hB
    have hE := List.all_eq_true.mp hB (A, sumTake 3 A, A.getD 16 0) hEntryMem
    dsimp only at hE
    rw [hcond] at hE
    simp only [Bool.false_eq_true, ↓reduceIte] at hE
    exact oneDirKilled_sound hAsort hE hfBA

end Zarankiewicz1617.Degrees17
