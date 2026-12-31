module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.matrixIntegral

import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos

/-! Proof of `MatrixChaos.ae_eq_of_isEnergyLimit`: two limits `𝓜_∞` as in Theorem 4.5(iii) agree almost surely
(well-definedness of the limit). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Well-definedness of "the limit `𝓜_∞`" (not a statement of the paper): two limits as in Theorem 4.5(iii) agree
almost surely, as measures with values in `Sym₊(d)`. -/
theorem ae_eq_of_isEnergyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {ν ν' : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens dens' : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsEnergyLimit hX β ν dens) (h' : IsEnergyLimit hX β ν' dens') :
    ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      matrixIntegral (ν ω) (fun x => f x • dens ω x) =
        matrixIntegral (ν' ω) (fun x => f x • dens' ω x) := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun he => hS.ne' (congrArg Prod.fst he)
  obtain ⟨E, hE⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne hk₀ hk₀1 hX β
  filter_upwards [h.2 E hE, h'.2 E hE] with ω hω hω'
  intro f hfc hfs
  exact tendsto_nhds_unique (hω f hfc hfs) (hω' f hfc hfs)

end MatrixChaos.Provider
