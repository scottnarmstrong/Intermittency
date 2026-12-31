module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Composition.Cocycle.Chain
import MatrixChaos.Composition.Cocycle.Det
import MatrixChaos.Composition.Cocycle.Flow

/-! Proof of `MatrixChaos.ae_compE_cocycle`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), (e.comp.cocycle): almost surely, for all `r ≤ s ≤ t` and `x`,
`Y_{r,t} = Y_{r,s} ∘ Y_{s,t}`, `det E_{s,t}(x) = 1` and `E_t(x) = E_{s,t}(x) E_s(Y_{s,t}(x))`. -/
theorem ae_compE_cocycle (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ r s t : ℝ≥0, r ≤ s → s ≤ t →
      compInvFlow φ r t ω = compInvFlow φ r s ω ∘ compInvFlow φ s t ω ∧
      ∀ x, (compE φ s t ω x).det = 1 ∧
        compE φ 0 t ω x = compE φ s t ω x * compE φ 0 s ω (compInvFlow φ s t ω x) := by
  filter_upwards [hφ.ae_comp hd hQ hW hg, det_jacobian_compFlow_eq_one hd hQ hW hg hφ] with ω
    hcomp hdet r s t hrs hst
  exact compE_cocycle_of_comp (fun s t hst => hφ.diffeo s t hst ω) hcomp hdet hrs hst

end MatrixChaos.Provider
