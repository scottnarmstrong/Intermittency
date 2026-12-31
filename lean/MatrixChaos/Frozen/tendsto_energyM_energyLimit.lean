module

import MatrixChaos.Provider.tendsto_energyM_energyLimit
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixIntegral

/-! # `tendsto_energyM_energyLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:401`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(v), first sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, there is
`q > 1` such that for every bounded Borel set `A`, `𝓜_t(A) → 𝓜_∞(A)` in `L^q(P)` as `t → ∞` and
almost surely as `t → ∞` along the integers; in particular `E[𝓜_∞(A)] = |A| Id`. -/
theorem tendsto_energyM_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) :
    ∃ q : ℝ, 1 < q ∧ ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Bornology.IsBounded A →
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
        (∀ i j, MemLp (fun ω => symRadonApply (ν ω) (dens ω) A i j) (ENNReal.ofReal q) P) ∧
        (∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
          IsJointVersion hX β E' →
          (∀ i j, Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω =>
              energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j - symRadonApply (ν ω) (dens ω) A i j)
              (ENNReal.ofReal q) P) atTop (𝓝 0)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E' n (A.indicator 1) ω) atTop
            (𝓝 (symRadonApply (ν ω) (dens ω) A))) ∧
        matrixIntegral P (fun ω => symRadonApply (ν ω) (dens ω) A) =
          (volume A).toReal • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.tendsto_energyM_energyLimit hd hS hΩ hk₀ hX hβ haE

end MatrixChaos
