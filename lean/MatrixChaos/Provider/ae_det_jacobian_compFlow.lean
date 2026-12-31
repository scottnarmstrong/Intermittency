module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Cocycle.Det

/-! Proof of `MatrixChaos.ae_det_jacobian_compFlow`: the `log det` route of the Euler Jacobian is
proved in `MatrixChaos.Composition.Cocycle.Det`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i): almost surely `det Dφ_{s,t} = 1` for all `s ≤ t`. -/
theorem ae_det_jacobian_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → ∀ x,
      (jacobian (fun y => (φ s t ω y : Fin d → ℝ)) x).det = 1 :=
  det_jacobian_compFlow_eq_one hd hQ hW hg hφ

end MatrixChaos.Provider
