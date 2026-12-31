module

public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Continuity of the angle between `Ae₁` and `Ae₂` off `{Ae₁ = 0} ∪ {Ae₂ = 0}`

`ang` is any function of two vectors equal to the unoriented angle off zero and to `θ₀` if one vanishes
(Corollary 3.8(c)). Composed with a continuous function it is continuous on the open set
`{A | A e₁ ≠ 0, A e₂ ≠ 0}` and measurable on `Mat d`. -/

public section

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ} {θ₀ : ℝ} {ang : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {e₁ e₂ : Fin d → ℝ}

/-- The open set of matrices with `A e₁ ≠ 0` and `A e₂ ≠ 0`. -/
theorem isOpen_mulVec_ne_zero (e₁ e₂ : Fin d → ℝ) :
    IsOpen {A : Matrix (Fin d) (Fin d) ℝ | A *ᵥ e₁ ≠ 0 ∧ A *ᵥ e₂ ≠ 0} := by
  have hc : ∀ e : Fin d → ℝ, Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ A *ᵥ e := fun e ↦ by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j, A i j * e j
    fun_prop
  exact (isOpen_ne.preimage (hc e₁)).inter (isOpen_ne.preimage (hc e₂))

/-- The angle is continuous where both vectors are nonzero. -/
theorem continuousOn_comp_ang (h1 : ∀ u v, u ≠ 0 → v ≠ 0 → ang u v =
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v))
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Φ (ang (A *ᵥ e₁) (A *ᵥ e₂)))
      {A | A *ᵥ e₁ ≠ 0 ∧ A *ᵥ e₂ ≠ 0} := by
  have hc : ∀ e : Fin d → ℝ, Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (WithLp.toLp 2 (A *ᵥ e) : EuclideanSpace ℝ (Fin d)) := fun e ↦ by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j, A i j * e j
    fun_prop
  refine hΦ.comp_continuousOn (ContinuousOn.congr ?_ fun A hA ↦ h1 _ _ hA.1 hA.2)
  unfold InnerProductGeometry.angle
  refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.div
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun A hA ↦ ?_)
  exact mul_ne_zero (norm_ne_zero_iff.2 fun h ↦ hA.1 (by simpa using h))
    (norm_ne_zero_iff.2 fun h ↦ hA.2 (by simpa using h))

/-- Measurability of `Φ ∘ ang (Ae₁, Ae₂)` on all of `Mat d`. -/
theorem measurable_comp_ang (h0 : ∀ u v, (u = 0 ∨ v = 0) → ang u v = θ₀)
    (h1 : ∀ u v, u ≠ 0 → v ≠ 0 → ang u v =
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v))
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ Φ (ang (A *ᵥ e₁) (A *ᵥ e₂)) := by
  classical
  have := ContinuousOn.measurable_piecewise (continuousOn_comp_ang (e₁ := e₁) (e₂ := e₂) h1 hΦ)
    (continuousOn_const (c := Φ θ₀)) (isOpen_mulVec_ne_zero e₁ e₂).measurableSet
  convert this using 1
  funext A
  by_cases hA : A *ᵥ e₁ ≠ 0 ∧ A *ᵥ e₂ ≠ 0
  · simp [Set.piecewise, hA]
  · rw [Set.piecewise_eq_of_notMem _ _ _ (show A ∉ {A : Matrix (Fin d) (Fin d) ℝ |
      A *ᵥ e₁ ≠ 0 ∧ A *ᵥ e₂ ≠ 0} from hA)]
    simp only [h0 _ _ (by tauto : A *ᵥ e₁ = 0 ∨ A *ᵥ e₂ = 0)]

end IntermittentField.Corollaries.Wedge
