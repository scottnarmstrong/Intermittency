module

import MatrixChaos.Provider.lintegral_iSup_opNorm_rpow_brownianSL_lt_top
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `lintegral_iSup_opNorm_rpow_brownianSL_lt_top`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:92`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(i), (e.bm.moments), second bound:
`E[sup_{0 ≤ s ≤ t} (|𝐅_s|^q + |𝐅_s⁻¹|^q)] < ∞` for all real `q` and `t ≥ 0` (operator norm), for
every continuous version of `𝐅`. -/
theorem lintegral_iSup_opNorm_rpow_brownianSL_lt_top (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) (q : ℝ) (t : ℝ≥0) :
    ∫⁻ ω, ⨆ s ≤ t, ENNReal.ofReal (matrixOpNorm (Y s ω) ^ q + matrixOpNorm (Y s ω)⁻¹ ^ q) ∂P
      < ⊤ :=
  by exact MatrixChaos.Provider.lintegral_iSup_opNorm_rpow_brownianSL_lt_top hd hG hY q t

end MatrixChaos
