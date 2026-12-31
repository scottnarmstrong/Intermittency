module

public import QuenchedIntermittency.Frozen.Defs.SkewC2
public import QuenchedIntermittency.Frozen.gradOfPartials_apply_single
public import QuenchedIntermittency.Frozen.Defs.restrictShellTriple

/-! # `restrictShell`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise in
/-- The restriction `j|_{D̄} ∈ 𝓑` of a shell `j ∈ 𝒥` (the elementwise sup norm on `Mat d`, whose
topology is Mathlib's entrywise one, is opened only for the chain rule in the proof). -/
@[expose] def restrictShell (j : ShellField d) : SkewC2 d :=
  ⟨restrictShellTriple j, by
    refine ⟨fun x i k ↦ j.property.2.2 x i k, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have h := (matEntries d).hasFDerivAt.comp x (j.property.1 x)
      refine (h.congr_fderiv (gradOfPartials_apply_single _).symm).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      simp only [extendCube, Metric.ball_subset_closedBall hy, dite_true]; rfl
    · have h := (derivEntries d).hasFDerivAt.comp x (j.property.2.1 x)
      refine (h.congr_fderiv (gradOfPartials_apply_single _).symm).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      simp only [extendCube, Metric.ball_subset_closedBall hy, dite_true]; rfl⟩

end

end QuenchedIntermittency
