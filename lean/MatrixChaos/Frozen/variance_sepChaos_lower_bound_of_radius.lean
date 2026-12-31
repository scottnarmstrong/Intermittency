module

import MatrixChaos.Provider.variance_sepChaos_lower_bound_of_radius
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `variance_sepChaos_lower_bound_of_radius`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:483`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(iii) for item (i), variance part: the statement of
`variance_sepChaos_lower_bound` holds if, in (K2), `φ` is supported in a ball `B(0, R)` of any
radius `R < ∞`. -/
theorem variance_sepChaos_lower_bound_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ R) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) :=
  by exact MatrixChaos.Provider.variance_sepChaos_lower_bound_of_radius hd hβ R hk₀ hX hE' he hv hvc hdiv hv0

end MatrixChaos
