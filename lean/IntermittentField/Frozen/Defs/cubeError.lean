module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Root.Moments.Centre

/-! # `cubeError`

Source: *The intermittent field*, `sections/05-dissipation.tex:3-8`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `ℰ^s_P = ℰ_s(P; 𝕒_P, σ̄_l)` with `𝕒_P = 𝕒_m − (𝕜_m − 𝕜_l)_P`, for the cube `P = x + □_l`,
`l ≤ m` ((8.1), `e.osc.shifted`); `ℰ_s` is AZ §5.1's `homogErrorS` (`R = I`) and the shift
`(𝕜_m − 𝕜_l)_P = (𝕒_m − 𝕒_l)_P` is AZ's `Root.rootCutoffShift` (AZ 07:102, `H_{P,m}`), as in AZ's
`pathError` (`pathError_eq_cubeError`). -/
@[expose] def cubeError (M : ABKModel d) (m : ℤ) (x : Vec d) (l : ℤ) (s : ℝ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  homogErrorS s 1 x l (fun z ↦ coeffField M.nu m ω z - Root.rootCutoffShift M.nu 1 x l m ω)
    (sigmaBar M l)

end

end IntermittentField
