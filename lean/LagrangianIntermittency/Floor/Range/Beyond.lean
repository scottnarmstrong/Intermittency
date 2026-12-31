module

public import LagrangianIntermittency.Floor.Face.Count
public import LagrangianIntermittency.Floor.Range.Bound

import AnomalousScaling.Frozen.neZero_of_model

/-! # Beyond `p_*`: `I_{m,n}(p) ≤ g_{m,n}^{p-p_*} I_{m,n}(p_*)` (`sections/06-floor.tex:66-70`)

On an event where `ζ_p ≥ a p` for every `p > 0`, (e.floor.count) gives `s(n;ξ) ≥ a`
(`lirange_floor_le_gradExp`), and then `ζ_p ≥ a (p-p_*) + β` as soon as `ζ_{p_*} ≥ β` in the form of
`lirange_bound` (`lirange_beyond`). -/

public section

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `ζ_p ≥ a p` for all `p > 0` gives `s(n;ξ) ≥ a`, by (e.floor.count). -/
theorem lirange_floor_le_gradExp (M : ABKModel d) (n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) {a : ℝ}
    (hf : ∀ p : ℝ, 0 < p → ((a * p : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω) :
    (a : EReal) ≤ lifaceGradExp M n ξ ω := by
  have hc : ∀ p : ℝ, 0 < p → ((a * p : ℝ) : EReal) ≤ (p : EReal) * lifaceGradExp M n ξ ω + d :=
    fun p hp ↦ (hf p hp).trans (liface_count M hp n ξ ω).2
  generalize lifaceGradExp M n ξ ω = s at hc
  induction s using EReal.rec with
  | bot =>
    have := hc 1 one_pos
    rw [EReal.coe_one, one_mul, EReal.bot_add] at this
    exact absurd this (not_le.2 (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe s =>
    refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h ↦ ?_)
    have hp : 0 < ((d : ℝ) + 1) / (a - s) := div_pos (by positivity) (by linarith)
    have := hc _ hp
    rw [← EReal.coe_mul, ← EReal.coe_natCast, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
    have h2 : ((d : ℝ) + 1) / (a - s) * (a - s) = d + 1 := div_mul_cancel₀ _ (by linarith)
    nlinarith

theorem lirange_gradSum_nonneg (M : ABKModel d) {p : ℝ} {m n : ℤ} (ξ : Vec d)
    (ω : ℤ → ShellField d) : 0 ≤ cellGradientSum M p m n ξ ω :=
  div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (mul_nonneg (by positivity)
    (vecNorm_nonneg _)) _) (Nat.cast_nonneg _)

/-- `T^p ≤ g^{p-p_*} T^{p_*}` for `0 ≤ T ≤ g`. -/
private theorem lirange_rpow_le {T g p ps : ℝ} (hps : 0 < ps) (hp : ps ≤ p) (hT : 0 ≤ T) (hTg : T ≤ g) :
    T ^ p ≤ g ^ (p - ps) * T ^ ps := by
  rw [show T ^ p = T ^ (p - ps) * T ^ ps by rw [← Real.rpow_add' hT (by linarith)]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT hTg (by linarith)) (Real.rpow_nonneg hT _)

/-- Monotonicity in the order, from the bound `T_y ≤ g_{m,n}(ξ)`. -/
theorem lirange_sum_le_max_pow (M : ABKModel d) {p ps : ℝ} (hps : 0 < ps) (hp : ps ≤ p) {m n : ℤ}
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    cellGradientSum M p m n ξ ω ≤
      lifaceGradMax M m n ξ ω ^ (p - ps) * cellGradientSum M ps m n ξ ω := by
  have := neZero_of_model M
  unfold cellGradientSum cellAvg lifaceGradMax
  set T : (cellIndex d n (m - 2)) → ℝ := fun y ↦ (3 : ℝ) ^ (-(m - n)) * vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hT
  have hT0 : ∀ y, 0 ≤ T y := fun _ ↦ mul_nonneg (by positivity) (vecNorm_nonneg _)
  by_cases hN : Nat.card (cellIndex d n (m - 2)) = 0
  · simp [hN]
  · have := Nat.finite_of_card_ne_zero hN
    have := Fintype.ofFinite (cellIndex d n (m - 2))
    have hpos : (0 : ℝ) < Nat.card (cellIndex d n (m - 2)) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ lirange_rpow_le hps hp (hT0 y)
      (le_ciSup (f := T) (Set.finite_range T).bddAbove y)

/-- `s(n;ξ) ≥ a` gives, for `ε > 0`, `g_{m,n}(ξ) ≤ 3^{-(a-ε)(m-n)}` eventually. -/
theorem lirange_gradMax_le (M : ABKModel d) (n : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) {a : ℝ}
    (hs : (a : EReal) ≤ lifaceGradExp M n ξ ω) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℤ in atTop, lifaceGradMax M m n ξ ω ≤
      Real.exp (-(a - ε) * ((m - n : ℤ) : ℝ) * Real.log 3) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : ((a - ε : ℝ) : EReal) < lifaceGradExp M n ξ ω :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hs
  filter_upwards [Filter.eventually_lt_of_lt_liminf h1, eventually_gt_atTop n] with m hm hmn
  have ht : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - n)
  have hg0 : 0 ≤ lifaceGradMax M m n ξ ω :=
    Real.iSup_nonneg fun _ ↦ mul_nonneg (by positivity) (vecNorm_nonneg _)
  by_cases hg : 0 < lifaceGradMax M m n ξ ω
  · rw [ENNReal.log_ofReal_of_pos hg, ← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
      ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at hm
    refine ((Real.log_lt_iff_lt_exp hg).1 ?_).le
    nlinarith
  · exact (not_lt.1 hg).trans (Real.exp_pos _).le

end LagrangianIntermittency
