module

import QuenchedIntermittency.Provider.hasPropertyAN_of_gaussian
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess

/-! # `hasPropertyAN_of_gaussian`

Source: *Quenched intermittency*, `sections/01-statements.tex:176-179`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.6(a) (`01-statements.tex:179`): if `𝐣_0` is a centred Gaussian random field in `𝒥`, the law has the
property (AN). -/
theorem hasPropertyAN_of_gaussian (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦ (ω 0).val.1 t.1 t.2.1 t.2.2)
      M.P.toMeasure) :
    HasPropertyAN M :=
  by exact QuenchedIntermittency.Provider.hasPropertyAN_of_gaussian d hd cstar hcstar γ hγ M hM hrot hG

end

end QuenchedIntermittency
