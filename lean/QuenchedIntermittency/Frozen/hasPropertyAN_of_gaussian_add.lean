module

import QuenchedIntermittency.Provider.hasPropertyAN_of_gaussian_add
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.Measure.Support
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess

/-! # `hasPropertyAN_of_gaussian_add`

Source: *Quenched intermittency*, `sections/01-statements.tex:176-178, sections/01-statements.tex:180`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.6(b) (`01-statements.tex:180`): if `𝐣_0 = 𝐠_0 + 𝐫_0` with `𝐠_0`, `𝐫_0` independent random fields in
`𝒥`, `𝐠_0` centred Gaussian, and the support of the law of `𝐫_0` in `𝒥` contained in that of `𝐠_0`, the law has the
property (AN). The decomposition is realized on some probability space carrying `j`, `g`, `r` with `j` of the law of
`𝐣_0` and `j = g + r` (value fields; the derivatives follow). -/
theorem hasPropertyAN_of_gaussian_add (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (j g r : Ω' → ShellField d) (hj : Measurable j) (hg : Measurable g) (hr : Measurable r)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hsum : ∀ ω' x, (j ω').val.1 x = (g ω').val.1 x + (r ω').val.1 x)
    (hindep : IndepFun g r P')
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P')
    (hsupp : (P'.map r).support ⊆ (P'.map g).support) :
    HasPropertyAN M :=
  by exact QuenchedIntermittency.Provider.hasPropertyAN_of_gaussian_add d hd cstar hcstar γ hγ M hM hrot Ω' P' j g r hj hg hr hlaw hsum hindep hG hsupp

end

end QuenchedIntermittency
