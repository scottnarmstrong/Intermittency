module

import MatrixChaos.Provider.ae_compE_cocycle
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE

/-! # `ae_compE_cocycle`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:235-240`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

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
        compE φ 0 t ω x = compE φ s t ω x * compE φ 0 s ω (compInvFlow φ s t ω x) :=
  by exact MatrixChaos.Provider.ae_compE_cocycle hd hQ hW hg hφ

end MatrixChaos
