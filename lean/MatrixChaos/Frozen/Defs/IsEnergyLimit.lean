module

public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.matrixIntegral

/-! # `IsEnergyLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:399`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `(ν, Π)` is the limit `𝓜_∞` of Theorem 4.5(iii) (`01-statements.tex:399`): for every `ω` a Radon
measure with values in `Sym₊(d)`, and almost surely `𝓜_t → 𝓜_∞` vaguely as `t → ∞`, i.e.
`∫ f d𝓜_t → ∫ f Π dν` for every `f ∈ C_c(ℝ^d)`, for every version of `E` which is jointly measurable
and continuous in `t`. -/
def IsEnergyLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ ω, IsSymPosRadon (ν ω) (dens ω)) ∧
    ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' →
      ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t f ω) atTop
          (𝓝 (matrixIntegral (ν ω) fun x => f x • dens ω x))

end MatrixChaos
