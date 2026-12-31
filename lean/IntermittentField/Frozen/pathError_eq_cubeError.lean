module

import IntermittentField.Provider.pathError_eq_cubeError
public import AnomalousScaling.Prelim.Defs.Paths
public import IntermittentField.Frozen.Defs.cubeError

/-! # `pathError_eq_cubeError`

Source: *The intermittent field*, `sections/05-dissipation.tex:3-8`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge to AZ's `pathError` (`e_l(x;m)`, AZ 05:215): at the path centre, AZ's error is `ℰ^{1/32}_P`. -/
theorem pathError_eq_cubeError (M : ABKModel d) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    {l m : ℤ} (hlm : l ≤ m) :
    haveI := neZero_of_model M
    pathError M.nu (sigmaBar M) T 1 ω x l m = cubeError M m (pathCentre T l x) l (1 / 32) ω :=
  by exact IntermittentField.Provider.pathError_eq_cubeError M T ω x hlm

end

end IntermittentField
