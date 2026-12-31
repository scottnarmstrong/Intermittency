module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Prelim.Defs.Error

/-! # `boundedCellError`

Source: *Quenched intermittency*, `sections/10-bounded.tex:5,29`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `ℰ(Q) = ℰ_{s,2,2}(Q; 𝕒_{n−2}, σ̄_{n−2})` for the cube `Q = z + □_n`, with `s = 1/32`
(`10-bounded.tex:5, 29`), at the viscosity `ν = M.nu`. `ℰ_{s,p,q}` is AZ's `homogError` (ABK26
Definition 2.4 with `a₀ = σ̄ I`, unrotated cube), `𝕒_{n−2}` is AZ's `coeffField`, `σ̄_{n−2}` AZ's
`sigmaBar`. -/
@[expose] def boundedCellError (M : ABKModel d) (z : Vec d) (n : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  homogError (1 / 32) (.finite 2) (.finite 2) 1 z n (fun x ↦ coeffField M.nu (n - 2) ω x)
    (sigmaBar M (n - 2))

end

end QuenchedIntermittency
