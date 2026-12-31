module

import MatrixChaos.Provider.funPairing_compE_eq_neg_integral
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.testMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `funPairing_compE_eq_neg_integral`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:259-264`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(i), (e.comp.ibp): almost surely, for all `t ≥ 0` and
`Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d})`, `⟨Φ, M^comp_t⟩ = -∫ (div Φ)(φ_{0,t}(y)) · y dy`; in particular
`∫ v(x) · (E_t(x) e) dx = 0` for every `e ∈ ℝ^d` and every divergence-free
`v ∈ C_c^∞(ℝ^d; ℝ^d)`. -/
theorem funPairing_compE_eq_neg_integral (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∀ᵐ ω ∂P,
      (∀ (t : ℝ≥0)
        (Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
        funPairing (testMatrix Φ) (compE φ 0 t ω) =
          -∫ y, ∑ j, (jacobian (fun z i => Φ i j z) (φ 0 t ω y)).trace * y j) ∧
      ∀ (t : ℝ≥0) (e : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → (∀ x, (jacobian v x).trace = 0) →
          ∫ x, v x ⬝ᵥ (compE φ 0 t ω x *ᵥ e) = 0 :=
  by exact MatrixChaos.Provider.funPairing_compE_eq_neg_integral hd hQ hW hγ hφ

end MatrixChaos
