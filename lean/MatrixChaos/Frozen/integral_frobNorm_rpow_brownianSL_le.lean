module

import MatrixChaos.Provider.integral_frobNorm_rpow_brownianSL_le
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_frobNorm_rpow_brownianSL_le`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:92`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(i), (e.bm.moments), first bound: `E[|𝐅_t|_F^q] ≤ d^{q/2} e^{q(q-1)t/2}` for
`q ≥ 2` and `t ≥ 0`. -/
theorem integral_frobNorm_rpow_brownianSL_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {q : ℝ} (hq : 2 ≤ q) (t : ℝ≥0) :
    Integrable (fun ω => frobNorm (brownianSL hG t ω) ^ q) P ∧
      ∫ ω, frobNorm (brownianSL hG t ω) ^ q ∂P ≤
        (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) * t / 2) :=
  by exact MatrixChaos.Provider.integral_frobNorm_rpow_brownianSL_le hd hG hq t

end MatrixChaos
