module

public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.ABKInputsP3

/-! # The common all-shell bound

The zero-shell law and the exact scaling of values and derivatives give
`sections/10-bounded.tex:5–8`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling.Root

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The size of a rescaled shell at a point. -/
theorem shellWeight_triadicScale (γ : ℝ) (k : ℤ) (j : ShellField d) (x : Vec d) :
    shellWeight k (ShellField.triadicScale γ k j) x =
      (3 : ℝ) ^ (γ * (k : ℝ)) * shellWeight 0 j (((3 : ℝ) ^ k)⁻¹ • x) := by
  let c : ℝ := (3 : ℝ) ^ (γ * (k : ℝ))
  let r : ℝ := (3 : ℝ) ^ k
  have hc : 0 < c := by dsimp only [c]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hval : ShellField.triadicScale γ k j x = c • j (r⁻¹ • x) :=
    ShellField.triadicScale_apply γ k j x
  have hd : (ShellField.triadicScale γ k j).deriv x = c • (r⁻¹ • j.deriv (r⁻¹ • x)) := by
    rw [ShellField.triadicScale, ShellField.rescale, ShellField.scale_deriv,
      ShellField.spatialScale_deriv]
    rfl
  have hD : (ShellField.triadicScale γ k j).secondDeriv x =
      c • ((r⁻¹) ^ 2 • j.secondDeriv (r⁻¹ • x)) := by
    rw [ShellField.triadicScale, ShellField.rescale, ShellField.scale_secondDeriv,
      ShellField.spatialScale_secondDeriv]
    rfl
  change _ = c * shellWeight 0 j (r⁻¹ • x)
  unfold shellWeight
  rw [hval, hd, hD, matrixOperatorNorm_smul_real, abs_of_pos hc]
  simp only [matrixDerivativeNorm_smul_of_nonneg, matrixSecondDerivativeNorm_smul_of_nonneg,
    hc.le, inv_nonneg.2 hr.le, sq_nonneg, zpow_zero, one_mul]
  rw [show (3 : ℝ) ^ (2 * k) = r ^ 2 by
    dsimp only [r]
    rw [mul_comm (2 : ℤ), zpow_mul]
    rfl, show (3 : ℝ) ^ k = r from rfl]
  field_simp [hr.ne']
  ring

private theorem shellSize_triadicScale_le_of_bounded {M₀ : ℝ} {j : ShellField d}
    (hj : IsBoundedShell j M₀) (γ : ℝ) (k : ℤ) :
    shellSize γ k Set.univ (ShellField.triadicScale γ k j) ≤ ENNReal.ofReal M₀ := by
  unfold shellSize
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun _ ↦ ?_
  rw [shellWeight_triadicScale, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
  apply ENNReal.ofReal_le_ofReal
  simpa only [shellWeight, zpow_zero, mul_zero, one_mul] using hj (((3 : ℝ) ^ k)⁻¹ • x)

/-- One almost-sure bound on the rescaled value and derivatives of every shell. -/
theorem ae_shellSize_le_of_bounded (M : ABKModel d) {M₀ : ℝ}
    (h₀ : ∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M₀) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℤ, shellSize M.gamma k Set.univ (ω k) ≤ ENNReal.ofReal M₀ := by
  refine ae_all_iff.2 fun k ↦ ?_
  have hS := measurableSet_le (measurable_shellSize (d := d) M.gamma k Set.univ)
    (measurable_const (a := ENNReal.ofReal M₀))
  have hk : M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) =
      (ShellField.zeroShellLaw M.P).toMeasure.map (ShellField.triadicScale M.gamma k) := by
    have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
    simpa only [ShellField.shellMarginalLaw, ProbabilityMeasure.toMeasure_map] using h
  have hEval (l : ℤ) : Measurable (fun ω : ℤ → ShellField d ↦ ω l) := measurable_pi_apply l
  apply (ae_map_iff (μ := M.P.toMeasure) (p := fun j ↦
    shellSize M.gamma k Set.univ j ≤ ENNReal.ofReal M₀) (hEval k).aemeasurable hS).1
  rw [hk]
  apply (ae_map_iff (ShellField.measurable_triadicScale M.gamma k).aemeasurable hS).2
  have hS' := (ShellField.measurable_triadicScale (d := d) M.gamma k) hS
  have hz : (ShellField.zeroShellLaw M.P).toMeasure = M.P.toMeasure.map
      (fun ω : ℤ → ShellField d ↦ ω 0) := by
    simp only [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map]
  rw [hz]
  exact (ae_map_iff (hEval 0).aemeasurable hS').2
    (h₀.mono fun ω hω ↦ shellSize_triadicScale_le_of_bounded hω M.gamma k)

end QuenchedIntermittency
