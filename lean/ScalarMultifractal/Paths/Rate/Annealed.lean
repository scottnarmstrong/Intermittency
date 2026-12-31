module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import ScalarMultifractal.Paths.Rate.Quenched

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Limit.Solution
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Tree.Reduction.Defs
import ScalarMultifractal.Increments.Upper

/-!
# The structure function of the path in the mean

`sections/12-paths.tex:36-48`. The expectation of the bound for one sample: a particle leaves the cell of scale
`l + 1` around its starting cell before the time `τ_n` with probability at most `C exp(-c 9^{l+1-n})`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

/-- **The annealed bound** for the structure function of the path by the increments of the inviscid solution. -/
theorem exists_lagStructureFn_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ → ∀ p : ℝ, 0 < p →
    ∃ (C c : ℝ) (J : ℕ), 0 < C ∧ 0 < c ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m n : ℤ) (j : ℕ), J ≤ j → n + j + 3 ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      AEMeasurable (fun ω ↦ incAvg (inviscidSolution m ξ ω) p (m - 2) (n + j + 2)) M.P.toMeasure →
      lagStructureFn M hd hγ p m n ξ ≤
        ENNReal.ofReal C * (∫⁻ ω, incAvg (inviscidSolution m ξ ω) p (m - 2) (n + j + 2) ∂M.P.toMeasure +
            ∫⁻ ω, ivlim_osc m ξ ω M.nu ^ p ∂M.P.toMeasure) +
          ENNReal.ofReal (C * ((3 : ℝ) ^ m) ^ p * Real.exp (-(c * 9 ^ (j + 1)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := exit_estimate d hd
  obtain ⟨C₁, ε₀, γ₁, Creg, CA, hC₁, -, -, hγ₁, -, hexit⟩ := hexit cstar hcstar
  obtain ⟨γ₂, hγ₂, hlim⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγle p hp ↦ ?_⟩
  have hCex0 : 0 < Cex := by linarith
  have hlog : 0 < |Real.log γ| := abs_pos.2 (Real.log_neg hγ.1 (by linarith [hγ.2])).ne
  have hb : 0 < C₁ * γ * |Real.log γ| ^ 6 := by have := hγ.1; positivity
  set b : ℝ := C₁ * γ * |Real.log γ| ^ 6
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (3 * Cex) (by norm_num : (1 : ℝ) < 9)
  set A : ℝ := 2 ^ p * 2 * 9 ^ d * 2 ^ p with hA
  have hA0 : 0 < A := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c : ℝ := min cex (Cex * b)⁻¹ with hc
  refine ⟨A * (1 + 2 ^ p) + 3 * Real.sqrt d ^ p, c, J, by positivity, by positivity, ?_⟩
  intro M hM hRot m n j hj hjm ξ hξ hmeas
  obtain ⟨hΞ, hex⟩ := hexit γ hγ (hγle.trans (min_le_left _ _)) M hM hRot
  obtain ⟨α, -, hlim⟩ := hlim γ hγ.1 (hγle.trans (min_le_right _ _))
  obtain ⟨hlim, -⟩ := hlim M hM hRot
  set P := M.P.toMeasure with hP
  set l : ℤ := n + j with hl
  set T : ℝ := 9 ^ (j + 1) with hT
  have hTe : (3 : ℝ) ^ (2 * (l + 1 - n)) = T := by
    rw [zpow_mul, hT, show l + 1 - n = ((j + 1 : ℕ) : ℤ) by push_cast; omega, zpow_natCast]; norm_num
  have hTJ : 3 * Cex ≤ T := hJ.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  set Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ↦ exitThreshold M Creg CA ε₀ (l + 1) (latticePt l y) with hΞd
  set bad : (Fin d → ℤ) → Set (ℤ → ShellField d) := fun y ↦ toMeasurable P {ω | T / Cex < Ξ y ω} with hbad
  set q : ℝ := Real.exp (-(c * T)) with hq
  have hbadP (y : Fin d → ℤ) : P (bad y) ≤ ENNReal.ofReal (2 * q) := by
    rw [hbad, measure_toMeasurable]
    refine ((hΞ _ _).2.2.2.1 _ ((le_div_iff₀ hCex0).2 hTJ)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    rw [div_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have hreg : ∀ᵐ ω ∂P, ω ∈ OmegaReg d γ := by
    obtain ⟨hmeas, hfull, -⟩ := ivbridge_regEvent_properties M hM hcstar.1
    have h : ∀ᵐ ω ∂P, ω ∈ ivbridge_regEvent M := (mem_ae_iff_prob_eq_one hmeas).2 hfull
    rw [← hM.1]
    exact h
  have hτ : 0 < diffusiveTime M n := Tree.lltree2_diffusiveTime_pos M n
  set S : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ivlim_osc m ξ ω M.nu with hS
  set I := (finite_cellIndex d l (m - 2)).toFinset with hI
  set K : ℝ≥0∞ := ((cellIndex d l (m - 2)).ncard : ℝ≥0∞) with hK
  have hK1 : K⁻¹ * (I.card : ℝ≥0∞) = 1 := inv_ncard_mul_card (by omega)
  set B : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ m) ^ p) with hB
  have hpt : ∀ᵐ ω ∂P, quenchedLagStructureFn M hd hγ p m n ξ ω ≤
      ENNReal.ofReal A * (incAvg (inviscidSolution m ξ ω) p (m - 2) (l + 2) + ENNReal.ofReal (2 ^ p) * S ω ^ p) +
        B * (ENNReal.ofReal q + K⁻¹ * ∑ y ∈ I, (bad y).indicator 1 ω) := by
    filter_upwards [hreg, hlim, ae_all_iff.2 fun y ↦ hex m n (by omega) (l + 1) (by omega) (latticePt l y)]
      with ω hω hu hE
    have h := startAverage_increment_le M hd hγ (l := l) hjm hω hξ (hu m ξ).1 hp (t := (diffusiveTime M n).toNNReal)
      (ε := ENNReal.ofReal q) (fun y ↦ (bad y).indicator 1 ω) (fun y _ x hx ↦ ?_)
    · refine h.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hA, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    · by_cases hy : ω ∈ bad y
      · rw [Set.indicator_of_mem hy]
        exact prob_le_one.trans le_add_self
      · have hle : Ξ y ω ≤ T / Cex := not_lt.1 fun h ↦ hy (subset_toMeasurable P _ h)
        rw [Set.indicator_of_notMem hy, add_zero]
        have h := hE y ω (Set.mem_insert _ _) _ hτ le_rfl (by
          rw [hTe]
          refine mul_le_mul_of_nonneg_right ?_ hτ.le
          rw [mul_comm]; exact (le_div_iff₀ hCex0).1 hle) x (by
          rw [add_sub_cancel_right]; exact subset_closure hx)
        refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
        rw [hTe, mul_div_cancel_right₀ _ hτ.ne']
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hmb (y : Fin d → ℤ) : MeasurableSet (bad y) := measurableSet_toMeasurable _ _
  have hm (y : Fin d → ℤ) : Measurable ((bad y).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) :=
    measurable_one.indicator (hmb y)
  have hms : Measurable fun ω ↦ ∑ y ∈ I, (bad y).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω :=
    Finset.measurable_fun_sum _ fun y _ ↦ hm y
  have hsum : K⁻¹ * ∑ y ∈ I, P (bad y) ≤ ENNReal.ofReal (2 * q) := by
    refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ hbadP y)).trans_eq ?_
    rw [nsmul_eq_mul, ← mul_assoc, hK1, one_mul]
  rw [lagStructureFn]
  refine (lintegral_mono_ae hpt).trans ?_
  have hm2 : Measurable fun ω ↦ B * (ENNReal.ofReal q + K⁻¹ * ∑ y ∈ I, (bad y).indicator 1 ω) :=
    (measurable_const.add (hms.const_mul _)).const_mul _
  rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeas,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one, lintegral_const_mul _ hms, lintegral_finsetSum _ fun y _ ↦ hm y]
  simp_rw [fun y ↦ lintegral_indicator_one (μ := P) (hmb y)]
  set X := ∫⁻ ω, incAvg (inviscidSolution m ξ ω) p (m - 2) (l + 2) ∂P
  set Y := ∫⁻ ω, S ω ^ p ∂P
  have h2 : (1 : ℝ) ≤ 1 + 2 ^ p := le_add_of_nonneg_right (by positivity)
  have hD : 0 < 3 * Real.sqrt d ^ p := by positivity
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' le_rfl (add_le_add (le_mul_of_one_le_left' ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left zero_le_one)) le_rfl))).trans (b := ENNReal.ofReal A * (ENNReal.ofReal (1 + 2 ^ p) * X +
        ENNReal.ofReal (1 + 2 ^ p) * Y)) ?_
    · rwa [ENNReal.one_le_ofReal]
    · rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hA0.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · refine (mul_le_mul' le_rfl (add_le_add le_rfl hsum)).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ A * (1 + 2 ^ p) * ((3 : ℝ) ^ m) ^ p * q := by positivity
    rw [← hq]
    linarith

end ScalarMultifractal.Paths.Rate
