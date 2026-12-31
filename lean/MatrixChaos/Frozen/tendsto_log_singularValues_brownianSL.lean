module

import MatrixChaos.Provider.tendsto_log_singularValues_brownianSL
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! # `tendsto_log_singularValues_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:118-122`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(iii), (e.bm.lyap): almost surely, the singular values
`s_1(𝐅_t) ≥ ⋯ ≥ s_d(𝐅_t)` satisfy `t⁻¹ log s_k(𝐅_t) → a_k - a_{k-1}` as `t → ∞`, for every
`1 ≤ k ≤ d` (for every continuous version `Y` of `𝐅`). Mathlib's `singularValues` is
zero-indexed: `s_{k+1} = singularValues k`. -/
theorem tendsto_log_singularValues_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) :
    ∀ᵐ ω ∂P, ∀ k < d,
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (Y t ω)).singularValues k))
        atTop (𝓝 (aK d (k + 1) - aK d k)) :=
  by exact MatrixChaos.Provider.tendsto_log_singularValues_brownianSL hd hG hY

end MatrixChaos
