module

import MatrixChaos.Provider.ae_transpose_mulVec_ne_zero_brownianSL
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `ae_transpose_mulVec_ne_zero_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:179`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.10, first sentence (the part outside the Itô characterization): for
`ξ ≠ 0`, almost surely `η_t = 𝐅_tᵗ ξ ≠ 0` for every `t ≥ 0` (for every continuous version of
`𝐅`). -/
theorem ae_transpose_mulVec_ne_zero_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω)ᵀ *ᵥ ξ ≠ 0 :=
  by exact MatrixChaos.Provider.ae_transpose_mulVec_ne_zero_brownianSL hd hG hY hξ

end MatrixChaos
