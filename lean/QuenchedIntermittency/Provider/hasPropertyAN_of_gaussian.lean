module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
import QuenchedIntermittency.Flat.AN.Gaussian.Main

/-! Proof of `QuenchedIntermittency.hasPropertyAN_of_gaussian` (Proposition 3.6(a),
`01-statements.tex:176-179`).

`qianG_hasPropertyAN_of_gaussian`: `𝐊_L` is a sum of independent centred Gaussian elements of `𝓑`, so
its law is a centred Gaussian measure with `0` in its support, and Lemma 9.4 applies. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 3.6(a) (`01-statements.tex:179`): if `𝐣_0` is a centred Gaussian random field in
`𝒥`, the law has the property (AN). -/
theorem hasPropertyAN_of_gaussian (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦ (ω 0).val.1 t.1 t.2.1 t.2.2)
      M.P.toMeasure) :
    HasPropertyAN M := by
  exact (fun _ _ _ _ _ ↦ qianG_hasPropertyAN_of_gaussian M hG) hd hcstar hγ hM hrot

end

end QuenchedIntermittency.Provider
