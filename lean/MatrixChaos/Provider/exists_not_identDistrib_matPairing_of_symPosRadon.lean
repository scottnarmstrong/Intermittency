module

public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Comparisons.Skew.NotIdentDistrib
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Proof of `MatrixChaos.exists_not_identDistrib_matPairing_of_symPosRadon`: Theorem 5.4(iii), last clause: `M` does
not have the law of a random Radon measure with values in `Sym₊(d)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iii), consequence for the separable chaos, last clause: in the setting of
Theorem 5.4(i), `M` does not have the law of a random Radon measure `𝓜(dx) = Π(x) ν(dx)` with
values in `Sym₊(d)` (whose pairings `⟨Φ, 𝓜⟩ = ∫ Φ : Π dν` are random variables). -/
theorem exists_not_identDistrib_matPairing_of_symPosRadon (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (_hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (_hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (_hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' := by
  refine Comparisons.exists_not_identDistrib_of_skew_eq_zero hd hS hΩ hne hk₀ hX hβ hM
    (fun Φ ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) fun φ J hJ ω' => ?_
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have hD (i j : Fin d) : dens ω' x j i = dens ω' x i j := by
    simpa using ((hν ω').posSemidef x).isHermitian.apply i j
  have hJ' (i j : Fin d) : J j i = -J i j := congrFun (congrFun hJ i) j
  have hfrob : frob (testMatrix (fun i j => J i j • φ) x) (dens ω' x) =
      ∑ i, ∑ j, J i j * φ x * dens ω' x i j :=
    frob_eq_sum_entries _ _
  have hswap : ∑ i, ∑ j, J i j * φ x * dens ω' x i j =
      -∑ i, ∑ j, J i j * φ x * dens ω' x i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hJ' i j, hD i j, neg_mul, neg_mul]
  change frob (testMatrix (fun i j => J i j • φ) x) (dens ω' x) = 0
  rw [hfrob]
  linarith

end MatrixChaos.Provider
