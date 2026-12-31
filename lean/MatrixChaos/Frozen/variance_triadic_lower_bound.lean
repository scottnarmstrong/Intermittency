module

import MatrixChaos.Provider.variance_triadic_lower_bound
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.triadicE
public import MatrixChaos.Frozen.Defs.alphaDisc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `variance_triadic_lower_bound`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:477-482`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(ii), (e.cmp.div.disc): there is `β₁ = β₁(d, κ₀) > 0` (with
`β₁ ≤ β₀(d, κ₀)`, which is rendered by the conclusion `m_β > 0 ∧ α_β^disc < d`) such that, for
`𝖢 = Ĉ`, every kernel which satisfies (K2) with constant `κ₀`, `0 < |β| < β₁`, every
divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)` with `v ≠ 0` and every `e ∈ S^{d-1}`,
`Var(∫ v · (m_β⁻¹ e^{β X_0(x)} e) dx) > 0`, this variance is at most
`Var(∫ v · (E_N^disc e) dx)` for every `N`, and at most `Var(⟨v, M^disc e⟩)`, where
`⟨v, M^disc e⟩` is the `L²(P)` limit of `∫ v · (E_N^disc e) dx`. -/
theorem variance_triadic_lower_bound (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ →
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
  by exact MatrixChaos.Provider.variance_triadic_lower_bound hd κ₀

end MatrixChaos
