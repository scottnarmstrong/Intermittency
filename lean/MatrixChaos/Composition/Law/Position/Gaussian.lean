module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin

/-! # Centred Gaussian vectors with scalar covariance -/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_id_stdGaussian_map_smul (c : ℝ) :
    ∫ z, id z ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := c • .id ℝ _
  have hL : (fun z : EuclideanSpace ℝ (Fin d) => c • z) = L := rfl
  have := ContinuousLinearMap.integral_id_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    IsGaussian.integrable_id L
  rw [hL]
  simpa only [integral_id_stdGaussian, map_zero, id_eq] using this

omit [IsProbabilityMeasure P] in
/-- A random vector with the law `𝒩(0, v Id)` has mean zero. -/
theorem integral_eq_zero_of_hasLaw_stdGaussian_map {Z : Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (h : HasLaw Z ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) P) :
    ∫ ω, Z ω ∂P = 0 := by
  rw [← integral_id_stdGaussian_map_smul (d := d) c, ← h.map_eq]
  exact (integral_map h.aemeasurable aestronglyMeasurable_id).symm

/-- The Gaussian law `𝒩(0, v Id)` of `ℝ^d` as the image of the standard Gaussian. -/
theorem hasLaw_of_hasGaussianLaw_cov {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasGaussianLaw Z P)
    (hm : ∫ ω, Z ω ∂P = 0) {v : ℝ} (hv : 0 ≤ v)
    (hc : ∀ i k, ∫ ω, Z ω i * Z ω k ∂P = if i = k then v else 0) :
    HasLaw Z ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => Real.sqrt v • z) P := by
  have hZm : AEMeasurable Z P := hZ.aemeasurable
  refine ⟨hZm, ?_⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := Real.sqrt v • .id ℝ _
  have hL : (fun z => Real.sqrt v • z) = L := rfl
  rw [hL]
  have h1 : IsGaussian (P.map Z) := hZ.isGaussian_map
  have h2 : IsGaussian ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) := inferInstance
  have hmean : (P.map Z)[id] = 0 := by
    rw [show (P.map Z)[id] = ∫ ω, Z ω ∂P from integral_map hZm aestronglyMeasurable_id, hm]
  have hmean' : ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L)[id] = 0 :=
    integral_id_stdGaussian_map_smul _
  refine IsGaussian.ext (hmean.trans hmean'.symm) ?_
  ext x y
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, covarianceBilin_map IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian]
  simp only [hmean, sub_zero]
  rw [integral_map hZm (by fun_prop)]
  have hL' (z : EuclideanSpace ℝ (Fin d)) : ContinuousLinearMap.adjoint L z = Real.sqrt v • z := by
    refine ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [L, inner_smul_right, inner_smul_left]
  have hmem (i : Fin d) : MemLp (fun ω => Z ω i) 2 P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hZ.memLp_two
  have hint (i k : Fin d) : Integrable (fun ω => Z ω i * Z ω k) P :=
    (hmem i).integrable_mul (hmem k)
  have e (ω : Ω) : (∑ i, inner ℝ (x.ofLp i) ((Z ω).ofLp i)) * ∑ i, inner ℝ (y.ofLp i) ((Z ω).ofLp i)
      = ∑ i, ∑ k, x.ofLp i * y.ofLp k * ((Z ω).ofLp i * (Z ω).ofLp k) := by
    simp only [Finset.sum_mul_sum, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [hL', PiLp.inner_apply, e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
  have e2 (i : Fin d) : ∫ ω, ∑ k, x.ofLp i * y.ofLp k * ((Z ω).ofLp i * (Z ω).ofLp k) ∂P =
      x.ofLp i * y.ofLp i * v := by
    rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _]
    simp [integral_const_mul, hc]
  simp only [e2]
  rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt hv, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

omit [IsProbabilityMeasure P] in
/-- The centred Gaussian laws `𝒩(0, v Id)` are symmetric. -/
theorem hasLaw_neg_stdGaussian_map {Z : Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (h : HasLaw Z ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) P) :
    HasLaw (fun ω => -Z ω) ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) P := by
  have hs : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => -z) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  refine ⟨h.aemeasurable.neg, ?_⟩
  rw [show (fun ω => -Z ω) = (fun z => -z) ∘ Z from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable, h.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun z : EuclideanSpace ℝ (Fin d) => -z) ∘ fun z => c • z) =
      (fun z => c • z) ∘ fun z => -z from by ext; simp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hs]

end MatrixChaos
