module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.neZero_of_model

/-!
# The error of a cube at a cutoff

`ℰ_s(Q; L) = ℰ_s(Q; a_L - H, σ̄_{min(i,L)})` for a cube `Q = x + □_i`, with `H = (k_L - k_i)_Q`
if `L ≥ i` and `H = 0` otherwise (`sections/09-two-levels.tex:29`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `ℰ_s(x + □_i; L)`. -/
@[expose] noncomputable def cubeError (M : ABKModel d) (s : ℝ) (x : Vec d) (i L : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  homogErrorS s 1 x i
    (fun y ↦ coeffField M.nu L ω y -
      if i ≤ L then volumeAverageMat (cube x i) (shellBand ω i L) else 0)
    (sigmaBar M (min i L))

end AnomalousScaling.TwoLevel
