module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Separable.Dist.Cauchy
import MatrixChaos.Common.RandDist.Existence
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.exists_isSepChaosLimit`: Theorem 4.4(i), second sentence: for `α_β < d` the random
distribution `M` with `E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` exists. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

private theorem sepDist_ae_eq_versions {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
    {A B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsJointVersion hX β A) (hB : IsJointVersion hX β B) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, A t ω =ᵐ[volume] B t ω := by
  let : MeasurableEq (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableEq (Fin d → Fin d → ℝ))
  have hm : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin d) | A t q.1 q.2 = B t q.1 q.2} :=
    measurableSet_eq_fun (hA.1 t) (hB.1 t)
  exact (Measure.ae_ae_comm hm).2 (.of_forall fun x => (hA.2 t x).trans (hB.2 t x).symm)

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(i), second sentence: if `α_β < d`, there is a random distribution `M` such that
`E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` for every `χ ∈ C_c^∞(ℝ^d)` and every `s > α_β / 2`. -/
theorem exists_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hα : β ^ 2 * tensorC σS2 σΩ2 < d) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M :=
  by
    obtain ⟨E', _, hE'⟩ := exists_isJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 hX β
    have hα₀ : 0 ≤ β ^ 2 * tensorC σS2 σΩ2 / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hS hΩ)) (by norm_num)
    obtain ⟨M, hM, hlim⟩ := exists_randomDistribution_of_cauchy hα₀ hE'.1
      (Separable.sepDist_localLp hd hS hΩ hne hk₀ hk₀1 hE')
      (Separable.sepDist_cauchy hd hS hΩ hne hk₀ hk₀1 hE' hα)
    refine ⟨M, hM, fun E'' hE'' χ s hs => (hlim χ s hs).congr fun t => ?_⟩
    apply lintegral_congr_ae
    filter_upwards [sepDist_ae_eq_versions hE' hE'' t] with ω hω
    have hp (Φ) : funPairing (testMatrix (testSmul χ Φ)) (E' t ω) =
        funPairing (testMatrix (testSmul χ Φ)) (E'' t ω) :=
      integral_congr_ae (hω.mono fun x hx => congrArg (frob (testMatrix (testSmul χ Φ) x)) hx)
    simp_rw [hp]

end MatrixChaos.Provider
