module

import MatrixChaos.Provider.indepFun_inv_mul_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `indepFun_inv_mul_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:94`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), second sentence: for `s, t ≥ 0`, `𝐅_t⁻¹ 𝐅_{t+s}` is independent of
`(𝐅_u)_{0 ≤ u ≤ t}` and has the law of `𝐅_s`. -/
theorem indepFun_inv_mul_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s t : ℝ≥0) :
    IndepFun (fun ω => (brownianSL hG t ω)⁻¹ * brownianSL hG (t + s) ω)
        (fun ω (u : Set.Iic t) => brownianSL hG u ω) P ∧
      IdentDistrib (fun ω => (brownianSL hG t ω)⁻¹ * brownianSL hG (t + s) ω) (brownianSL hG s)
        P P :=
  by exact MatrixChaos.Provider.indepFun_inv_mul_brownianSL hd hG s t

end MatrixChaos
