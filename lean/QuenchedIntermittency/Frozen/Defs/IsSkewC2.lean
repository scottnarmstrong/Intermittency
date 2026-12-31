module

public import QuenchedIntermittency.Frozen.Defs.C2Triple
public import QuenchedIntermittency.Frozen.Defs.extendCube
public import QuenchedIntermittency.Frozen.Defs.gradOfPartials

/-! # `IsSkewC2`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The source condition of (e.AN.space) on a triple `(b, ∂b, ∂²b)`: `b` antisymmetric on `D̄`, and
at every point of the open cube `D`, `∇b = (∂_l b)_l` and `∇(∂_l b) = (∂_m ∂_l b)_m`. -/
@[expose] def IsSkewC2 (b : C2Triple d) : Prop :=
  (∀ (x : Metric.closedBall (0 : Vec d) (1 / 2)) (i k : Fin d), b.1 x i k = -b.1 x k i) ∧
  ∀ (x : Vec d) (hx : x ∈ Metric.ball (0 : Vec d) (1 / 2)),
    HasFDerivAt (extendCube b.1)
      (gradOfPartials fun l ↦ b.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l) x ∧
    HasFDerivAt (extendCube b.2.1)
      (gradOfPartials fun m l ↦ b.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) x

end

end QuenchedIntermittency
