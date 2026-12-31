module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Comparisons.CompSym.NotIdentDistrib
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Proof of `MatrixChaos.exists_not_identDistrib_compLimit_of_symPosRadon`: Theorem 5.4(iii), last
clause (`sections/01-statements.tex:516`): `M^comp` does not have the law of a random Radon measure
with values in `Sym₊(d)`. The pairing `∫ (ζ J) : Π dν` vanishes since `J` is skew and `Π` is
symmetric. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem exists_not_identDistrib_compLimit_of_symPosRadon (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (_hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' := by
  refine Comparisons.exists_not_identDistrib_compLimit_of_skew_eq_zero hd hQ hW hγ hφ hM
    (fun Φ ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) fun ζ J hJ ω' => ?_
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have hD (i j : Fin d) : dens ω' x j i = dens ω' x i j := by
    simpa using ((hν ω').posSemidef x).isHermitian.apply i j
  have hJ' (i j : Fin d) : J j i = -J i j := congrFun (congrFun hJ i) j
  have hswap : ∑ i, ∑ j, J i j * ζ x * dens ω' x i j =
      -∑ i, ∑ j, J i j * ζ x * dens ω' x i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hJ' i j, hD i j, neg_mul, neg_mul]
  change frob (testMatrix (fun i j => J i j • ζ) x) (dens ω' x) = 0
  rw [show frob (testMatrix (fun i j => J i j • ζ) x) (dens ω' x) =
    ∑ i, ∑ j, J i j * ζ x * dens ω' x i j from frob_eq_sum_entries _ _]
  linarith

end MatrixChaos.Provider
