module

public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscidIncrement`

Source: *The intermittent field*, `sections/01-statements.tex:468-475`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The spatial average over `A_* = □_{-2}` of `|u⁰₀[e](x + z) − u⁰₀[e](x)|^p` for one shell realization `ω`, at a
displacement `z` of Euclidean length at most `3⁻⁴` and an order `p > 0` (where the formula makes sense; the papers
restrict the order). It is the sample of (3.40)–(3.41) of *The intermittent field* (`z = r v`), of Quenched Theorem
3.13 (`z = r v`) and of *The multifractal structure*'s `J̃_p(r; ξ)` (`z ∈ B_r`). -/
@[expose] def inviscidIncrement {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (_hp : 0 < p)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((3 : ℝ) ^ (-4 : ℤ)))
    (ω : ℤ → ShellField d) : ℝ :=
  haveI : NeZero d := ⟨by omega⟩
  let e' := WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))
  let z' := WithLp.ofLp (z : EuclideanSpace ℝ (Fin d))
  volumeAverage (cube 0 (-2)) fun x ↦
    |inviscidSolution 0 e' ω (x + z') - inviscidSolution 0 e' ω x| ^ p

end

end IntermittentField
