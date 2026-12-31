module

public import MatrixChaos.Frozen.Defs.noiseH
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `noiseConst`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:410-413`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- `c_{γ,k₀}` of (e.noise.const): `∫ e^{-γ H(w)} dw` if `γ > d`, and `|S^{d-1}| e^{-d H(e_1)}` if
`γ = d`, written as `∫_{S^{d-1}} e^{-d H(θ)} dσ(θ)` with the surface measure `σ` (Mathlib's
`volume.toSphere`, of total mass `|S^{d-1}|`), which is the same number for radial `k₀` (used only
for `γ ≥ d`). -/
noncomputable def noiseConst (d : ℕ) (γ : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  if γ = d then
    ∫ θ, Real.exp (-(d * noiseH k₀ (θ : EuclideanSpace ℝ (Fin d))))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  else ∫ w, Real.exp (-(γ * noiseH k₀ w))

end MatrixChaos
