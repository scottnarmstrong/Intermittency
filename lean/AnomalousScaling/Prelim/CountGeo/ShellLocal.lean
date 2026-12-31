module

public import AnomalousScaling.Prelim.CountGeo.ShellSize
import AnomalousScaling.Prelim.Count.ShellColumns
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability

/-!
# The size of a shell on an open set is integral-local

`M_k(V) = countShellSup γ k V` is measurable for the integral-generated local σ-algebra `lihLocalSigma V`
of the shell, for every open `V` (each point of `V` has a closed ball inside `V`, so the values and the first
and second derivatives at the points of `V` are `lihLocalSigma V`-measurable; the supremum is taken over a
countable dense subset of `V`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `ω ↦ M_k(V)` depends on the shell `j_k` through its integral-local σ-algebra on `V`, for open `V`. -/
theorem countShellSup_measurable_lihLocalSigma (γ : ℝ) (k : ℤ) {V : Set (Vec d)} (hV : IsOpen V) :
    Measurable[ShellField.lihLocalSigma V] (fun j : ShellField d ↦ countShellSup γ k V j) := by
  let : MeasurableSpace (ShellField d) := ShellField.lihLocalSigma V
  let f : ShellField d → V → ℝ≥0∞ := fun j y ↦ ENNReal.ofReal (countShellSize γ k j y.1)
  have hc (j : ShellField d) : Continuous (f j) := ENNReal.continuous_ofReal.comp
    ((continuous_countShellSize_point γ k j).comp continuous_subtype_val)
  have hm (y : V) : Measurable (fun j ↦ f j y) := by
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV y.1 y.2
    have hr2 : 0 < r / 2 := half_pos hr
    have hb : Metric.closedBall y.1 (r / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrV
    refine ENNReal.measurable_ofReal.comp ?_
    let : BorelSpace (Mat d) := Algsuperdiff.Section3.Provider.BadEvents.instBorelSpaceMatElementwise d
    have h0 : Measurable fun j : ShellField d ↦ j y.1 :=
      Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        Algsuperdiff.Section3.Provider.BadEvents.measurable_entry_eval_lihLocalSigma hr2 hb a b
    have h1 := Algsuperdiff.Section3.Provider.BadEvents.measurable_eval_deriv_lihLocalSigma hr2 hb
    have h2 := Algsuperdiff.Section3.Provider.BadEvents.measurable_eval_secondDeriv_lihLocalSigma hr2 hb
    exact measurable_const.mul (((ShellField.continuous_matrixOperatorNorm.measurable.comp h0).add
      (measurable_const.mul (ShellField.matrixDerivativeNorm_continuous.measurable.comp h1))).add
      (measurable_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.measurable.comp h2)))
  have H := measurable_count_iSup (f := f) hc hm
  have he : (fun j : ShellField d ↦ ⨆ y : V, f j y) =
      fun j : ShellField d ↦ countShellSup γ k V j :=
    funext fun j ↦ iSup_subtype'' V (fun y ↦ ENNReal.ofReal (countShellSize γ k j y))
  exact he ▸ H

end AnomalousScaling
