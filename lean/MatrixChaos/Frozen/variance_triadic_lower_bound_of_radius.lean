module

import MatrixChaos.Provider.variance_triadic_lower_bound_of_radius
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.triadicE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `variance_triadic_lower_bound_of_radius`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:483`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(iii) for item (ii), variance part: the statement of
`variance_triadic_lower_bound` holds if, in (K2), `φ` is supported in a ball `B(0, R)` of any
radius `R < ∞`, with the same `β₁ = β₁(d, κ₀)` for every `R` ("`β₁` is unchanged", 11:22). -/
theorem variance_triadic_lower_bound_of_radius (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (R : ℝ) (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2Radius k₀ κ₀ φ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
          (∀ x, (jacobian v x).trace = 0) → v ≠ 0 →
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          0 < variance (fun ω => ∫ x, v x ⬝ᵥ
            (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ∧
          (∀ N : ℕ, variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤
            variance (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) P) ∧
          ∀ Z : Ω → ℝ, MemLp Z 2 P →
            Tendsto (fun N : ℕ => eLpNorm
              (fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω) 2 P) atTop (𝓝 0) →
            variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤ variance Z P :=
  by exact MatrixChaos.Provider.variance_triadic_lower_bound_of_radius hd κ₀

end MatrixChaos
