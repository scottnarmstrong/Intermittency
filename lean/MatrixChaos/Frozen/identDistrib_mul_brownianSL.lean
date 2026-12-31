module

import MatrixChaos.Provider.identDistrib_mul_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `identDistrib_mul_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:147`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `01-statements.tex:147` (by Proposition 2.5(ii)): the product of two independent random matrices
with the laws of `𝐅_s` and `𝐅_t` has the law of `𝐅_{s+t}`. -/
theorem identDistrib_mul_brownianSL (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (s t : ℝ≥0) {A B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : IdentDistrib A (brownianSL hG₀ s) P P₀) (hB : IdentDistrib B (brownianSL hG₀ t) P P₀)
    (hAB : IndepFun A B P) :
    IdentDistrib (fun ω => A ω * B ω) (brownianSL hG₀ (s + t)) P P₀ :=
  by exact MatrixChaos.Provider.identDistrib_mul_brownianSL hd hG₀ s t hA hB hAB

end MatrixChaos
