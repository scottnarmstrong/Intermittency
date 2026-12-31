module

import MatrixChaos.Provider.identDistrib_conj_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `identDistrib_conj_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:94`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), first sentence: for every `R ∈ O(d)` the process `(R 𝐅_t Rᵗ)_t` has the
law of `(𝐅_t)_t` (finite-dimensional distributions). -/
theorem identDistrib_conj_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {n : ℕ}
    (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => R * brownianSL hG (t i) ω * Rᵀ) (fun ω i => brownianSL hG (t i) ω)
      P P :=
  by exact MatrixChaos.Provider.identDistrib_conj_brownianSL hd hG hR t

end MatrixChaos
