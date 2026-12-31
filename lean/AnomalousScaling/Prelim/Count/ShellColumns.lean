module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Model.Core.Model
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Bases

/-!
# Measurable shell columns of the count array

Each column in the second array of AZ 05:280 has a single shell index.
This gives joint independence across columns, including for marked paths.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem continuous_countShellSize_point (γ : ℝ) (k : ℤ) (j : ShellField d) :
    Continuous (countShellSize γ k j) :=
  continuous_const.mul
    (((ShellField.continuous_matrixOperatorNorm.comp j.1.1.continuous).add
      (continuous_const.mul
        (ShellField.matrixDerivativeNorm_continuous.comp (ShellField.deriv j).continuous))).add
      (continuous_const.mul
        (ShellField.matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv j).continuous)))

theorem continuous_countShellSize_shell (γ : ℝ) (k : ℤ) (y : Vec d) :
    Continuous (fun j : ShellField d ↦ countShellSize γ k j y) :=
  continuous_const.mul
    (((ShellField.continuous_matrixOperatorNorm.comp (ShellField.continuous_eval y)).add
      (continuous_const.mul
        (ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv y)))).add
      (continuous_const.mul
        (ShellField.matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv y))))

theorem measurable_count_iSup {X Ω : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace Ω] {f : Ω → X → ℝ≥0∞}
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ x, Measurable (fun ω ↦ f ω x)) :
    Measurable (fun ω ↦ ⨆ x, f ω x) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable S := hSc.to_subtype
  have he (ω : Ω) : (⨆ x, f ω x) = ⨆ x : S, f ω x := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x : S ↦ le_iSup (f ω) (x : X))
    let P : Set X := {z | f ω z ≤ ⨆ x : S, f ω x}
    have hSP : S ⊆ P := fun z hz ↦ le_iSup (fun x : S ↦ f ω x) ⟨z, hz⟩
    exact closure_minimal hSP (isClosed_le (hc ω) continuous_const) (hSd x)
  rw [funext he]
  exact Measurable.iSup fun x : S ↦ hm x

theorem measurable_countShell_iSup (γ : ℝ) (k : ℤ) (U : Set (Vec d)) :
    Measurable (fun j : ShellField d ↦ ⨆ y ∈ U, ENNReal.ofReal (countShellSize γ k j y)) := by
  let f : ShellField d → U → ℝ≥0∞ := fun j y ↦ ENNReal.ofReal (countShellSize γ k j y.1)
  have hc (j : ShellField d) : Continuous (f j) := ENNReal.continuous_ofReal.comp
    ((continuous_countShellSize_point γ k j).comp continuous_subtype_val)
  have hm (y : U) : Measurable (fun j ↦ f j y) := ENNReal.measurable_ofReal.comp
    (continuous_countShellSize_shell γ k y.1).measurable
  have H := measurable_count_iSup (f := f) hc hm
  have he : (fun j : ShellField d ↦ ⨆ y : U, f j y) =
      fun j : ShellField d ↦ ⨆ y ∈ U, ENNReal.ofReal (countShellSize γ k j y) :=
    funext fun j ↦ iSup_subtype'' U (fun y ↦ ENNReal.ofReal (countShellSize γ k j y))
  exact he ▸ H

/-- The normalized size of one shell is measurable and finite on each path cube. -/
theorem measurable_countZeta (γ : ℝ) (T : Finset ℤ) (x : Vec d) (l k : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ countZeta γ T ω x l k) :=
  (measurable_countShell_iSup γ k (cube (pathCentre T l x) l)).comp (measurable_pi_apply k)

/-- Each shell supremum in the count is finite. -/
theorem countZeta_lt_top (γ : ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d) (l k : ℤ) :
    countZeta γ T ω x l k < ∞ := by
  let U := cube (pathCentre T l x) l
  obtain ⟨C, hC⟩ := (cube_isDomain (pathCentre T l x) l).2.1.isCompact_closure
    |>.exists_bound_of_continuousOn (continuous_countShellSize_point γ k (ω k)).continuousOn
  have h : countZeta γ T ω x l k ≤ ENNReal.ofReal C := by
    refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self (countShellSize γ k (ω k) y)).trans (by
      simpa only [Real.norm_eq_abs] using hC y (subset_closure (s := U) hy))
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- Independent columns for the entire array of normalized shell sizes. -/
theorem iIndepFun_countZeta_columns (M : ABKModel d) (γ : ℝ) (T : Finset ℤ) (x : Vec d) :
    iIndepFun (fun k (ω : ℤ → ShellField d) l ↦ countZeta γ T ω x l k) M.P.toMeasure := by
  exact M.shellPrefix.independent.comp
    (fun k j l ↦ ⨆ y ∈ cube (pathCentre T l x) l, ENNReal.ofReal (countShellSize γ k j y))
    (fun k ↦ Measurable.of_eval fun l ↦ measurable_countShell_iSup γ k (cube (pathCentre T l x) l))

end AnomalousScaling
