module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import IntermittentField.Frozen.Defs.sphereProb

/-! # `dissipationMoment`

Source: *The intermittent field*, `sections/01-statements.tex:206-211`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝒟_q(N)` (e.inviscid.D, `01-statements.tex:210`) for an energy measure `μ = M_γ` of `D̄` (`m = 0`):
`E ⨍_{Q ∈ 𝒞_{−N}(A_*)} ∫_{𝕊^{d−1}} (ξ·𝕐_Q ξ)^q dσ(ξ)` with `𝕐_Q = |Q|⁻¹ M_γ(Q)`. -/
@[expose] def dissipationMoment (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (q : ℝ) (N : ℤ) (_hN : 2 ≤ N) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
    ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
      (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
        μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
        (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q
      ∂sphereProb d) ∂M.P.toMeasure

end

end IntermittentField
