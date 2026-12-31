module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant

import AnomalousScaling.Root.ExpA.ShellMean
import AnomalousScaling.Model.Core.Facts

/-!
# The covariance of one shell (`sections/10-second.tex:91-92`)

`sospecK μ₀ a b l c z = E[J_{ab}(z) J_{lc}(0)]` for `J` of law `μ₀` on `ShellField d`, with
`μ₀ = (law of the shell 0 of M)`. Moment control from AZ `eLpNorm_shellSize_box_le`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- `𝖪_{ab,lc}(z) = E[J_{ab}(z) J_{lc}(0)]` (`sections/10-second.tex:91`), for the law `μ₀` of `J`. -/
@[expose] noncomputable def sospecK (μ₀ : Measure (ShellField d)) (a b l c : Fin d)
    (z : Vec d) : ℝ :=
  ∫ j, j z a b * j 0 l c ∂μ₀

/-- A random variable dominating the shell and its two derivatives on the ball `‖x‖ ≤ R`, in `L²`. -/
theorem sospec_dominator (M : ABKModel d) (R : ℝ) :
    ∃ G : ShellField d → ℝ, MemLp G 2 (M.P.toMeasure.map fun ω ↦ ω 0) ∧
      ∀ᵐ j ∂(M.P.toMeasure.map fun ω ↦ ω 0), ∀ x : Vec d, ‖x‖ ≤ R →
        Book.Ch02.matrixOperatorNorm (j x) ≤ G j ∧
          ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ G j ∧
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤ G j := by
  obtain ⟨C, -, hC⟩ := Root.eLpNorm_shellSize_box_le d R
  have hC := hC M 0 0 0 le_rfl 2 one_le_two
  simp only [zpow_zero, mul_one] at hC
  set X : ShellField d → ℝ≥0∞ := Root.shellSize M.gamma 0 (closedBall 0 R) with hX
  have hXm : Measurable X := Root.measurable_shellSize _ _ _
  have hP : Measurable fun ω : ℤ → ShellField d ↦ ω 0 := measurable_pi_apply 0
  have hmap : eLpNorm X 2 (M.P.toMeasure.map fun ω ↦ ω 0) < ∞ := by
    have h2 : ENNReal.ofReal 2 = 2 := by simp
    rw [h2] at hC
    rw [eLpNorm_map_measure hXm.aestronglyMeasurable hP.aemeasurable]
    exact hC.trans_lt ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ j ∂(M.P.toMeasure.map fun ω ↦ ω 0), X j < ∞ := by
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hXm.aestronglyMeasurable).1 hmap
    have := ae_lt_top' (hXm.enorm.pow_const _).aemeasurable h2.ne
    filter_upwards [this] with j hj
    simpa using hj
  have hmem : MemLp (fun j ↦ (X j).toReal) 2 (M.P.toMeasure.map fun ω ↦ ω 0) := by
    refine lt_of_le_of_lt (eLpNorm_mono_enorm hXm.ennreal_toReal.aestronglyMeasurable
      fun j ↦ ?_) hmap
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨fun j ↦ (X j).toReal, hmem, ?_⟩
  filter_upwards [hfin] with j hj x hx
  have h1 : ENNReal.ofReal (Root.shellWeight 0 j x) ≤ X j := by
    simp only [hX, Root.shellSize, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    exact le_iSup₂ (f := fun x (_ : x ∈ closedBall (0 : Vec d) R) ↦
      ENNReal.ofReal (Root.shellWeight 0 j x)) x (mem_closedBall_zero_iff.2 hx)
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hj.ne).1 h1
  simp only [Root.shellWeight, zpow_zero, one_mul, mul_zero] at h2
  have := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j x)
  have := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
  have := Book.Ch02.matrixOperatorNorm_nonneg (j x)
  exact ⟨by linarith, by linarith, by linarith⟩

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)

include hlaw

theorem sospec_integrable_mul (z w : Vec d) (a b l c : Fin d) :
    Integrable (fun j : ShellField d ↦ j z a b * j w l c) μ₀ := by
  obtain ⟨G, hG, hb⟩ := sospec_dominator M (max ‖z‖ ‖w‖)
  rw [hlaw] at hG hb
  refine (hG.integrable_mul hG).mono' ?_ ?_
  · exact ((ShellField.measurable_eval_entry z a b).mul
      (ShellField.measurable_eval_entry w l c)).aestronglyMeasurable
  · filter_upwards [hb] with j hj
    have h1 := (hj z (le_max_left _ _)).1
    have h2 := (hj w (le_max_right _ _)).1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans h1)
      ((Book.Ch02.abs_entry_le_matrixOperatorNorm _ l c).trans h2) (abs_nonneg _)
      ((abs_nonneg _).trans ((Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans h1))

end IntermittentField
