module

import IntermittentField.Provider.not_separableChaos
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.triadicE
public import IntermittentField.Frozen.Defs.signedGradientPairing

/-! # `not_separableChaos`

Source: *The intermittent field*, `sections/01-statements.tex:451-454`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(d) (`01-statements.tex:451-454`). With `b_γ` the constant of Theorem 3.1(b) and
`⟨M_γ e, w⟩ = b_γ⁻¹ ⟨𝟙_D J⁰₀, w eᵀ⟩`: (1) almost surely `⟨M_γ e, w⟩ = 0` for every `e` and every
divergence-free `w ∈ C_c^∞(D; ℝ^d)`; (2) on every nonempty open `U ⊆ D` there is a nonzero divergence-free
`w ∈ C_c^∞(U; ℝ^d)` such that, for every unit `e`, the law of `⟨M_γ e, w⟩` differs from the law of `⟨w, M e⟩`
for the continuous separable ordered chaos `M` with covariance `Ĉ`, a (K2) kernel equal to one at the origin
and intensity `α² ∈ (0, d)` (every `L²(ℙ)` limit `Z` of `∫ w · (E_t e) dx`, every jointly measurable version
`E'`), and from that of its triadic version for `0 < |α| < α₀` (`α₀` may depend on the kernel and on `U`; `Z`
every `L²(ℙ)` limit of `∫ w · (E_N^disc e) dx`). "The law of `M_γ` on `U` differs" is witnessed by one test
function: the laws of the pairings with `w` differ. -/
theorem not_separableChaos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j) ∧
      let pair : (ℤ → ShellField d) → (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
        fun ω w e ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e)
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (e : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
        tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        (∀ x, (MatrixChaos.jacobian w x).trace = 0) → pair ω w e = 0) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
        U ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
      ∃ w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
        tsupport w ⊆ U ∧ (∀ x, (MatrixChaos.jacobian w x).trace = 0) ∧ w ≠ 0 ∧
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          (∀ β : ℝ, β ≠ 0 → β ^ 2 < d →
            ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, MatrixChaos.SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
              (hX : MatrixChaos.IsSepNoise P' X (1 / 2) (1 / 2) k₀)
              (E' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              MatrixChaos.IsJointVersion hX β E' →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun t : ℝ≥0 ↦
                eLpNorm (fun ω' ↦ (∫ x, w x ⬝ᵥ (E' t ω' x *ᵥ e)) - Z ω') 2 P') atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z M.P.toMeasure P') ∧
          ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, MatrixChaos.SatisfiesK2 k₀ 1 φ →
          ∃ α₀ : ℝ, 0 < α₀ ∧
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℕ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              MatrixChaos.IsTriadicNoise P' X (1 / 2) (1 / 2) k₀ →
              (∀ k, Measurable (Function.uncurry (X k))) →
            ∀ β : ℝ, 0 < |β| → |β| < α₀ →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun N : ℕ ↦ eLpNorm (fun ω' ↦
                (∫ x, w x ⬝ᵥ (MatrixChaos.triadicE P' X β N ω' x *ᵥ e)) - Z ω') 2 P')
                atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z M.P.toMeasure P' :=
  by exact IntermittentField.Provider.not_separableChaos d hd cstar hcstar

end

end IntermittentField
