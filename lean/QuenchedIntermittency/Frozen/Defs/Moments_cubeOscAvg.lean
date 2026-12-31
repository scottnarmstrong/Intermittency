module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Weighted.Children.TreeChild

/-! # `Moments.cubeOscAvg`

Source: *Quenched intermittency*, `sections/03-moments.tex:78-81, sections/03-moments.tex:90-94`. -/

@[expose] public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- The oscillation `M(x + □_{i+4}; u_m[ξ])` of the solution on a cube contained in `□_m`. -/
noncomputable def cubeOscAvg (M : ABKModel d) (i m : ℤ) (x ξ : Vec d)
    (_hU : cube x (i + 4) ⊆ cube 0 m) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (cubeOscillation (cube x (i + 4)) (i + 4)
    (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0))

end QuenchedIntermittency.Moments
