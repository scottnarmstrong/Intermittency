module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

/-! # Additional compact vocabulary for *Lagrangian intermittency*'s moment and exponent targets -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

/-! ### Observables specific to the moment and exponent results -/

/-- The height error profile `B_R(H)`. -/
def heightError (R H : ℝ) : ℝ :=
  min ((1 + R) * H) (H + 1 / 2 * Real.log (1 + R))

/-- The order-p flatness of the stopped increment. -/
def lagFlatness (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  lagAvg .inc P ν p m n / lagAvg .inc P ν 2 m n ^ (p / 2)

/-- The normalized dissipation of one cell. -/
def cellDissipationRatio (P : Measure (Env d)) (ν : ℝ) (m n : ℤ)
    (ξ : Vec d) (z : Fin d → ℤ) (ω : Env d) : ℝ :=
  dissipation ν m (cube (latticePt n z) n) ξ ω / effectiveDiffusivity P ν m

/-- The cube-scale Péclet number. -/
def pecletNumber (P : Measure (Env d)) (ν : ℝ) (m : ℤ) : ℝ :=
  effectiveDiffusivity P ν m / ν

/-- The moment of the pointwise gradient averaged over the starting cube and the slope. -/
def pointwiseGradMoment (P : Measure (Env d)) (ν p : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (volume (cube (0 : Vec d) (m - 2)))⁻¹ * (∫⁻ x in cube 0 (m - 2),
      ENNReal.ofReal (vnorm ((solution (cube 0 m) (coeffField ν m ω) ξ.1.ofLp).2 x) ^ p))
    ∂sphereProb d) ∂P

/-- Root-mean-square oscillation about the average on a cube. -/
def cellOscillation (Q : Set (Vec d)) (u : Vec d → ℝ) : ℝ :=
  Real.sqrt (⨍ x in Q, (u x - ⨍ y in Q, u y) ^ 2)

/-- The normalized cell-gradient moment in one environment. -/
def cellGradientSum (ν p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d n (m - 2)) fun z ↦
    ((3 : ℝ) ^ (-(m - n)) * vnorm (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ)) ^ p

/-- The lower exponent of the cell-gradient moment in one environment. -/
def quenchedExponent (ν p : ℝ) (n : ℤ) (ξ : Vec d) (ω : Env d) : EReal :=
  Filter.liminf (fun m : ℤ ↦ -ENNReal.log (ENNReal.ofReal (cellGradientSum ν p m n ξ ω)) *
    ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

/-- The lower exponent of the expected cell-gradient moment. -/
def annealedExponent (P : Measure (Env d)) (ν p : ℝ) (n : ℤ) (ξ : Vec d) : EReal :=
  Filter.liminf (fun m : ℤ ↦
    -ENNReal.log (∫⁻ ω, ENNReal.ofReal (cellGradientSum ν p m n ξ ω) ∂P) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

end
end IntermittencyChallenge
end
