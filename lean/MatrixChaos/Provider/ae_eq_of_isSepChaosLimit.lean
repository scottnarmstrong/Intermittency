module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Common.RandDist.Uniqueness

/-! Proof of `MatrixChaos.ae_eq_of_isSepChaosLimit`: two random distributions with the property of Theorem 4.4(i)
agree almost surely (well-definedness of the limit `M`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Well-definedness of "the limit `M`" of Theorem 4.4 (not a statement of the paper): two random distributions with
the property of Theorem 4.4(i) agree almost surely. -/
theorem ae_eq_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {M M' : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) (hM' : IsSepChaosLimit hX β M') :
    ∀ᵐ ω ∂P, M ω = M' ω :=
  by
    obtain ⟨E', _, hE'⟩ := exists_isJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 hX β
    obtain ⟨s, hs⟩ := exists_gt (β ^ 2 * tensorC σS2 σΩ2 / 2)
    exact ae_eq_of_tendsto_sobolevNegNorm hE'.1 hM.1 hM'.1
      (fun χ => hM.2 E' hE' χ s hs) (fun χ => hM'.2 E' hE' χ s hs)

end MatrixChaos.Provider
