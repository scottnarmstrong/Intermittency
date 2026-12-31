module

import MatrixChaos.Provider.existsUnique_tendsto_compEulerFlow
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compEulerFlow

/-! # `existsUnique_tendsto_compEulerFlow`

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

/-- Proposition 3.3(i), first assertion, without stochastic integrals: equation (e.comp.flow) has a unique
solution: for `s ≤ t` and `x ∈ ℝ^d`, the Euler compositions over the dyadic partitions of `[s, t]` converge in
`L²(P)`, and the limit is unique modulo `P`-null sets. -/
theorem existsUnique_tendsto_compEulerFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] EuclideanSpace ℝ (Fin d), MemLp L 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L ω) 2 P)
        atTop (𝓝 0) :=
  by exact MatrixChaos.Provider.existsUnique_tendsto_compEulerFlow hd hQ hW hg hst x

end MatrixChaos
