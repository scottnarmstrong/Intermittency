module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Conditional expectation of the compensated squared increment

If `X` and `X² − A` are martingales and `X_u, X_v ∈ L²` then
`𝔼[(X_v − X_u)² − (A_v − A_u) | ℱ_u] = 0` for `u ≤ v`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LagrangianIntermittency.Laws.QuadVar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The compensated squared increment of `X` between `u ≤ v` has vanishing `ℱ_u`-conditional
expectation. -/
lemma llqv_condExp_increment (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    {X A : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hXA : Martingale (fun t ω ↦ X t ω ^ 2 - A t ω) ℱ P) {u v : ℝ≥0} (huv : u ≤ v)
    (hu : MemLp (X u) 2 P) (hv : MemLp (X v) 2 P) :
    P[fun ω ↦ (X v ω - X u ω) ^ 2 - (A v ω - A u ω) | ℱ u] =ᵐ[P] 0 := by
  have hZ : StronglyMeasurable[ℱ u] (X u) := hX.1 u
  have ha : StronglyMeasurable[ℱ u] fun ω ↦ X u ω ^ 2 - A u ω := hXA.1 u
  have iY : Integrable (fun ω ↦ X v ω ^ 2 - A v ω) P := hXA.integrable v
  have iZY : Integrable (fun ω ↦ 2 * (X u ω * X v ω)) P :=
    (hu.integrable_mul hv).const_mul 2
  have iR : Integrable (fun ω ↦ 2 * X u ω ^ 2 - (X u ω ^ 2 - A u ω)) P :=
    (hu.integrable_sq.const_mul 2).sub (hXA.integrable u)
  have hR : StronglyMeasurable[ℱ u] fun ω ↦ 2 * X u ω ^ 2 - (X u ω ^ 2 - A u ω) :=
    ((hZ.pow 2).const_mul 2).sub ha
  have eq : (fun ω ↦ (X v ω - X u ω) ^ 2 - (A v ω - A u ω)) = fun ω ↦
      ((X v ω ^ 2 - A v ω) - 2 * (X u ω * X v ω)) + (2 * X u ω ^ 2 - (X u ω ^ 2 - A u ω)) := by
    ext ω; ring
  have e1 := hXA.2 u v huv
  have e2 := hX.2 u v huv
  have e3 : P[fun ω ↦ 2 * (X u ω * X v ω) | ℱ u] =ᵐ[P] fun ω ↦ 2 * (X u ω * X u ω) := by
    have := condExp_mul_of_stronglyMeasurable_left hZ (hu.integrable_mul hv)
      (hv.integrable one_le_two)
    have h2 := condExp_smul (m := ℱ u) (μ := P) (2 : ℝ) (fun ω ↦ X u ω * X v ω)
    rw [show (2 : ℝ) • (fun ω ↦ X u ω * X v ω) = fun ω ↦ 2 * (X u ω * X v ω) by
      ext; simp] at h2
    filter_upwards [this, e2, h2] with ω h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    have h1' : P[fun ω ↦ X u ω * X v ω | ℱ u] ω = X u ω * P[X v | ℱ u] ω := h1
    rw [h3, h1', h2]
  have e4 := condExp_of_stronglyMeasurable (μ := P) (ℱ.le u) hR iR
  rw [eq]
  refine (condExp_add (iY.sub iZY) iR (ℱ u)).trans ?_
  filter_upwards [condExp_sub iY iZY (ℱ u), e1, e3] with ω h2 h3 h4
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h2 h3 h4 ⊢
  rw [h2, h3, h4, e4]
  ring
