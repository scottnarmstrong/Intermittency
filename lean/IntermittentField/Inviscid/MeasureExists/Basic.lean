module

public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.MeasureExists.Static
import IntermittentField.Inviscid.Measure.Assembly.Polar
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.IntegralMeasurable
import IntermittentField.Inviscid.Uniqueness.Viscous

/-!
# Linearity and measurability of the two sides of Step 5

`ivmeasC_A` is linear in the test function, `∫ᵛ h dμ` is linear for continuous `h` and measures
carried by `D̄`, the triangle inequality for the operator norm of a sum, and the measurability in `ω`
of `ivmeasC_A M ν ω g` and `∫ᵛ g dμ ω`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The entries of `ivmeasC_A` as an integral over `D`. -/
theorem ivmex_A_entry (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (h : Vec d → ℝ)
    (a b : Fin d) : ivmeasC_A M ν ω h a b = ∫ y in ball (0 : Vec d) (1 / 2),
      ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
        (h y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b) := by
  rw [ivmeasC_A_apply, integral_const_mul, ivmeasA_cube_zero]

/-- `ivmeasC_A` is additive in the test function (continuous test functions). -/
theorem ivmex_A_sub (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {f g : Vec d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ivmeasC_A M ν ω (fun x ↦ f x - g x) = ivmeasC_A M ν ω f - ivmeasC_A M ν ω g := by
  ext a b
  rw [Matrix.sub_apply, ivmex_A_entry, ivmex_A_entry, ivmex_A_entry,
    ← integral_sub (ivmeasB_integrable_entry M ν ω a b hf) (ivmeasB_integrable_entry M ν ω a b hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)

omit [NeZero d] in
/-- A vector measure carried by the open ball `D` is carried by `D̄`. -/
theorem ivmex_carried_closedBall {μ : VectorMeasure (Vec d) (Mat d)}
    (h : ∀ E, MeasurableSet E → μ E = μ (E ∩ ball (0 : Vec d) (1 / 2))) (E : Set (Vec d))
    (hE : MeasurableSet E) : μ E = μ (E ∩ closedBall (0 : Vec d) (1 / 2)) := by
  rw [h E hE, h (E ∩ closedBall (0 : Vec d) (1 / 2)) (hE.inter measurableSet_closedBall), Set.inter_assoc,
    Set.inter_eq_right.2 ball_subset_closedBall]

/-- `∫ (g - h) dν = ∫ g dν - ∫ h dν` for continuous `g, h` and `ν` carried by a compact set. -/
theorem ivmex_integral_sub {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set X}
    (hK : IsCompact K) {ν : VectorMeasure X F} (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K))
    {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ᵛ x, (g x - h x) ∂•ν = ∫ᵛ x, g x ∂•ν - ∫ᵛ x, h x ∂•ν := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have := ivuniq_isFiniteMeasure_variation ν
  exact VectorMeasure.integral_sub (ivuniq_integrable hK hν hg) (ivuniq_integrable hK hν hh)

/-- The matrix `ivmeasC_A M ν ω g` is measurable in `ω`. -/
theorem ivmex_measurable_A (M : ABKModel d) (ν : {v : ℝ // 0 < v}) {g : Vec d → ℝ} (hg : Continuous g) :
    Measurable fun ω ↦ ivmeasC_A M ν ω g :=
  measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ by
    simp only [ivmeasC_A_apply]
    exact measurable_const.mul (ivuniq_measurable_energyIntegral ν.2 0 hg a b)

omit [NeZero d] in
/-- `ω ↦ ∫ g dμ ω` is measurable for a random measure carried by `D̄`. -/
theorem ivmex_measurable_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Ω → VectorMeasure (Vec d) (Mat d)}
    (hmeas : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E)
    (h : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ ball (0 : Vec d) (1 / 2))) {g : Vec d → ℝ}
    (hg : Continuous g) : Measurable fun ω ↦ ∫ᵛ x, g x ∂•μ ω :=
  ivuniq_measurable_integral (isCompact_closedBall (0 : Vec d) (1 / 2)) hmeas
    (fun ω ↦ ivmex_carried_closedBall (h ω)) hg

omit [NeZero d] in
/-- Triangle inequality for three summands. -/
theorem ivmex_op_add₃ (A B C : Mat d) :
    matrixOperatorNorm (A + B + C) ≤ matrixOperatorNorm A + matrixOperatorNorm B + matrixOperatorNorm C := by
  have h2 : ∀ X Y : Mat d, matrixOperatorNorm (X + Y) ≤ matrixOperatorNorm X + matrixOperatorNorm Y := fun X Y ↦ by
    have := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (X + Y) X
    rwa [add_sub_cancel_left] at this
  exact (h2 _ _).trans (by linarith [h2 A B])

end IntermittentField
