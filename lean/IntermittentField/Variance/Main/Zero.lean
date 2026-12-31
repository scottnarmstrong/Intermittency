module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.inner_smallest_scale
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Variance.Fresh.Variance
import IntermittentField.Variance.Main.Basic
import IntermittentField.Variance.Main.Theta
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The case `g = 0` of Corollary 3.12(b) (`06-genealogy.tex:171`)

For `n = m - 2` there is one cell, `𝔹_{□_{m-2}} = Q_{□_m}` (the inner matrix), and
`Var[w ψ(Q)] ≤ 2 L² E ‖Q - Id‖²`, which is `≤ C L² γ` by Proposition 3.8(a).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem crvar2_cellAvg_self (l : ℤ) (F : (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d l l) (fun y ↦ F y) = F 0 := by
  rw [gndesc_cellAvg_congr_set (Fresh.cellIndex_self_eq_singleton d l)]
  simp [cellAvg, finsum_unique]

theorem crvar2_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℝ}
    (hN : AEStronglyMeasurable N μ) {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm N (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal r) :
    ∫⁻ ω, ENNReal.ofReal (N ω ^ 2) ∂μ ≤ ENNReal.ofReal (r ^ 2) := by
  have h2 : (ENNReal.ofReal 2) = 2 := by simp
  rw [h2, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hN] at h
  have h3 := pow_le_pow_left' h 2
  simp only [ENNReal.toReal_ofNat] at h3
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h3
  norm_num at h3
  have h4 : ∫⁻ ω, ENNReal.ofReal (N ω ^ 2) ∂μ = ∫⁻ ω, ‖N ω‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [h4, ENNReal.ofReal_pow hr]
  exact h3

theorem crvar2_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ m : ℤ, ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Lψ : ℝ), (∀ A B, |ψ A - ψ B| ≤ Lψ * matrixOperatorNorm (A - B)) →
      variance (fun ω ↦ cellAvg (cellIndex d (m - 2) (m - 2)) fun y ↦
          w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt (m - 2) y) (m - 2)) ω))
        M.P.toMeasure ≤ C * Lψ ^ 2 * γ := by
  obtain ⟨γ₀, C, hγ₀, -, hC1, H⟩ := (inner_smallest_scale d hd cstar hcstar).2
  refine ⟨2 * C ^ 2, γ₀, hγ₀, fun γ hγ hγle M hM hRot m w hw ψ Lψ hL ↦ ?_⟩
  have hQm : Measurable fun ω ↦ innerMatrix M.nu_pos m 0 ω :=
    Fresh.measurable_innerMatrix M.nu_pos m (0 : Vec d)
  have hψm : Measurable ψ := crvar2_measurable_of_lipschitz hL
  have hZ (ω : ℤ → ShellField d) : cellAvg (cellIndex d (m - 2) (m - 2)) (fun y ↦
      w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt (m - 2) y) (m - 2)) ω)) =
      w 0 * ψ (innerMatrix M.nu_pos m 0 ω) := by
    rw [crvar2_cellAvg_self (m - 2) (fun y ↦ w y * ψ (cubeMatrix M.nu_pos m 0
      (cube (latticePt (m - 2) y) (m - 2)) ω))]
    simp only [TwoLevel.latticePt_zero, ← cubeMatrix_eq_innerMatrix M.nu_pos m (0 : Vec d) ω]
  simp_rw [hZ]
  set f : (ℤ → ShellField d) → ℝ := fun ω ↦ w 0 * ψ (innerMatrix M.nu_pos m 0 ω) with hf
  have hfm : Measurable f := measurable_const.mul (hψm.comp hQm)
  set c : ℝ := w 0 * ψ 1 with hc
  set N : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos m 0 ω - 1)
    with hN
  have hNm : AEStronglyMeasurable N M.P.toMeasure :=
    Block.blk_aestronglyMeasurable_norm (hQm.aemeasurable.sub_const (1 : Mat d))
  have hE := (H γ hγ hγle M hM hRot).1.2 m
  have hlp := hE.2 2 (by norm_num)
  have hsq := crvar2_lintegral_sq_le hNm (by positivity) hlp
  have hpt (ω : ℤ → ShellField d) : (f ω - c) ^ 2 ≤ Lψ ^ 2 * N ω ^ 2 := by
    have h1 : |ψ (innerMatrix M.nu_pos m 0 ω) - ψ 1| ≤ Lψ * N ω := hL _ _
    have h2 : |f ω - c| ≤ Lψ * N ω := by
      have : f ω - c = w 0 * (ψ (innerMatrix M.nu_pos m 0 ω) - ψ 1) := by simp only [hf, hc]; ring
      rw [this, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw 0)).trans h1
    calc (f ω - c) ^ 2 = |f ω - c| ^ 2 := (sq_abs _).symm
      _ ≤ (Lψ * N ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  have hint : ∫ ω, (f ω - c) ^ 2 ∂M.P.toMeasure ≤ Lψ ^ 2 * ((C * √(2 * γ)) ^ 2) := by
    refine crvar2_integral_le (by positivity) (fun ω ↦ sq_nonneg _)
      ((hfm.sub_const c).pow_const 2).aestronglyMeasurable ?_
    calc ∫⁻ ω, ENNReal.ofReal ((f ω - c) ^ 2) ∂M.P.toMeasure
        ≤ ∫⁻ ω, ENNReal.ofReal (Lψ ^ 2) * ENNReal.ofReal (N ω ^ 2) ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal (Lψ ^ 2) * ∫⁻ ω, ENNReal.ofReal (N ω ^ 2) ∂M.P.toMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Lψ ^ 2) * ENNReal.ofReal ((C * √(2 * γ)) ^ 2) :=
          mul_le_mul' le_rfl hsq
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hv : variance f M.P.toMeasure = variance (fun ω ↦ f ω - c) M.P.toMeasure :=
    (variance_sub_const hfm.aestronglyMeasurable c).symm
  have hv2 := variance_le_expectation_sq (μ := M.P.toMeasure) (X := fun ω ↦ f ω - c)
    (hfm.sub_const c).aestronglyMeasurable
  rw [hv]
  refine hv2.trans (hint.trans (le_of_eq ?_))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end IntermittentField
