module

public import IntermittentField.Inviscid.MeasureExists.Basic
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Restricting `Mg` to the open ball `D` (Step 5, 07:281)

The energy measure of `D = □_0` is `μ = Mg|_D`. It has no mass on `∂D` by construction, agrees with `Mg`
on test functions supported in `D`, is carried by `D` and by `D̄`, and is positive semidefinite.
-/

public section

open MeasureTheory Metric Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} (Mg : VectorMeasure (Vec d) (Mat d))

/-- `Mg|_D` is carried by `D`. -/
theorem ivmex_restrict_carried (E : Set (Vec d)) (hE : MeasurableSet E) :
    Mg.restrict (ball (0 : Vec d) (1 / 2)) E = Mg.restrict (ball (0 : Vec d) (1 / 2))
      (E ∩ ball (0 : Vec d) (1 / 2)) := by
  rw [VectorMeasure.restrict_apply _ measurableSet_ball hE,
    VectorMeasure.restrict_apply _ measurableSet_ball (hE.inter measurableSet_ball), Set.inter_assoc,
    Set.inter_self]

/-- `Mg|_D` is carried by `D̄`. -/
theorem ivmex_restrict_closure (E : Set (Vec d)) (hE : MeasurableSet E) :
    Mg.restrict (ball (0 : Vec d) (1 / 2)) E = Mg.restrict (ball (0 : Vec d) (1 / 2))
      (E ∩ closure (ball (0 : Vec d) (1 / 2))) := by
  rw [closure_ball _ (by norm_num), VectorMeasure.restrict_apply _ measurableSet_ball hE,
    VectorMeasure.restrict_apply _ measurableSet_ball (hE.inter measurableSet_closedBall),
    Set.inter_assoc, Set.inter_eq_right.2 ball_subset_closedBall]

/-- `Mg|_D E = Mg (E ∩ D)` is positive semidefinite if `Mg` is. -/
theorem ivmex_restrict_psd (hpsd : ∀ E, MeasurableSet E → (Mg E).PosSemidef) (E : Set (Vec d))
    (hE : MeasurableSet E) : (Mg.restrict (ball (0 : Vec d) (1 / 2)) E).PosSemidef := by
  rw [VectorMeasure.restrict_apply _ measurableSet_ball hE]
  exact hpsd _ (hE.inter measurableSet_ball)

/-- The integral against `Mg|_D` only sees `D`. -/
theorem ivmex_restrict_integral (f : Vec d → ℝ) :
    ∫ᵛ x, f x ∂•Mg.restrict (ball (0 : Vec d) (1 / 2)) =
      ∫ᵛ x, (ball (0 : Vec d) (1 / 2)).indicator f x ∂•Mg :=
  (VectorMeasure.integral_indicator measurableSet_ball).symm

/-- Test functions supported in `D` have the same integral against `Mg` and `Mg|_D`. -/
theorem ivmex_restrict_integral_test {g : Vec d → ℝ} (hg : tsupport g ⊆ ball (0 : Vec d) (1 / 2)) :
    ∫ᵛ x, g x ∂•Mg.restrict (ball (0 : Vec d) (1 / 2)) = ∫ᵛ x, g x ∂•Mg := by
  rw [ivmex_restrict_integral, Set.indicator_eq_self.2 ((subset_tsupport g).trans hg)]

variable [NeZero d] in
/-- `ivmeasC_A M ν ω f` only depends on `f` on `D`. -/
theorem ivmex_A_congr (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {f g : Vec d → ℝ} (h : ∀ x ∈ ball (0 : Vec d) (1 / 2), f x = g x) :
    ivmeasC_A M ν ω f = ivmeasC_A M ν ω g := by
  ext a b
  rw [ivmex_A_entry, ivmex_A_entry]
  exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp only [h x hx]

end IntermittentField
