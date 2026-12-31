module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.Defs.Solutions

/-! # `chainOscillation`

Source: *The intermittent field*, `sections/01-statements.tex:562-567`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `M_i = 3^{−i} ‖u − (u)_{P_i}‖_{L̲²(P_i)}`, `u = u_m[e]`, `P_i = y + □_i`, `y = 3^n z`
((4.12), `e.chain.def`). -/
@[expose] def chainOscillation (M : ABKModel d) (m : ℤ) (e : Vec d) (n : ℤ) (z : Fin d → ℤ) (i : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  cubeOscillation (cube (latticePt n z) i) i
    (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0)

end

end IntermittentField
