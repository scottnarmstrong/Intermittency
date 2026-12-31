module

public import AnomalousScaling.Prelim.Defs.Paths
public import IntermittentField.Frozen.Defs.cubeError

/-! Proof of the theorem `IntermittentField.pathError_eq_cubeError` (`sections/05-dissipation.tex:3-8`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem pathError_eq_cubeError (M : ABKModel d) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    {l m : ℤ} (hlm : l ≤ m) :
    haveI := neZero_of_model M
    pathError M.nu (sigmaBar M) T 1 ω x l m = cubeError M m (pathCentre T l x) l (1 / 32) ω := by
  simp only [pathError, cubeError, Root.rootCutoffShift, hlm, ↓reduceIte]

end IntermittentField.Provider
