module

import MatrixChaos.Provider.itoEquation_transpose_brownianSL
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `itoEquation_transpose_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:94`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(ii), `01-statements.tex:94`: `𝐅ᵗ` solves `d𝐅ᵗ = dGᵗ 𝐅ᵗ`. -/
theorem itoEquation_transpose_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG)) :
    IsSlBrownian P (fun t ω => (G t ω)ᵀ) (1 / 2) (1 / 2) ∧
    ∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t (2 ^ n) ω i j)
      atTop (fun ω => ((Y t ω)ᵀ - 1) i j) :=
  by exact MatrixChaos.Provider.itoEquation_transpose_brownianSL hd hG hY

end MatrixChaos
