module

import MatrixChaos.Provider.aK_sub_aK
public import MatrixChaos.Frozen.Defs.aK
public import Mathlib.Probability.Martingale.Basic

/-! # `aK_sub_aK`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:118-122`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- (e.bm.lyap), the closed form: `a_k - a_{k-1} = d (d - 2k + 1) / (2 (d - 1)(d + 2))` for
`1 ≤ k ≤ d`. -/
theorem aK_sub_aK (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    aK d k - aK d (k - 1) =
      d * ((d : ℝ) - 2 * k + 1) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)) :=
  by exact MatrixChaos.Provider.aK_sub_aK hd hk hkd

end MatrixChaos
