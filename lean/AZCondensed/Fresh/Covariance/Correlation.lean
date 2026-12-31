module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Mathlib.MeasureTheory.Function.L2Space
import AZCondensed.Fresh.Covariance.Trace
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Distributional tests of matrix correlations -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ}

private theorem eq_of_integral_mul_coordDeriv_eq_zero [NeZero d] {f : Vec d → ℝ}
    (hf : Continuous f)
    (h : ∀ (i : Fin d) (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, f x * euclideanCoordDeriv i ψ x) = 0) (x y : Vec d) :
    f x = f y := by
  have hh : IsWeaklyHarmonicOn Set.univ f := by
    intro φ hφ hc _
    simp only [Measure.restrict_univ, euclideanCoordLaplacian, Finset.mul_sum]
    have hi (i : Fin d) : Integrable (fun x ↦ f x * euclideanCoordSecondDeriv i i φ x) :=
      hf.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (contDiff_euclideanCoordSecondDeriv hφ i i).continuous
        (hasCompactSupport_euclideanCoordSecondDeriv hc i i)
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact Finset.sum_eq_zero fun i _ ↦ h i (euclideanCoordDeriv i φ)
      (contDiff_euclideanCoordDeriv hφ i) (hasCompactSupport_euclideanCoordDeriv hc i)
  have hs := (contDiff_and_laplacian_eq_zero_of_continuous_weaklyHarmonic hf hh).1
  have hcoord (i : Fin d) : euclideanCoordDeriv i f = 0 := by
    have hc : Continuous (euclideanCoordDeriv i f) := (contDiff_euclideanCoordDeriv hs i).continuous
    have h₁ : HasWeakPartialDerivOn Set.univ i f (euclideanCoordDeriv i f) := by
      intro φ hφ hφc _
      simp only [Measure.restrict_univ]
      have hb := integral_mul_euclideanCoordDeriv_eq_neg_integral_euclideanCoordDeriv_mul
        hφ hs hφc i
      simpa only [euclideanCoordDeriv, mul_comm, neg_neg] using (congrArg Neg.neg hb).symm
    have h₂ : HasWeakPartialDerivOn Set.univ i f 0 := by
      intro φ hφ hφc _
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul, integral_zero, neg_zero, euclideanCoordDeriv] using h i φ hφ hφc
    have hae := HasWeakPartialDerivOn.ae_eq isOpen_univ (hc.locallyIntegrable.locallyIntegrableOn Set.univ)
      (continuous_const.locallyIntegrable.locallyIntegrableOn Set.univ) h₁ h₂
    rw [Measure.restrict_univ] at hae
    exact Measure.eq_of_ae_eq hae hc (continuous_const : Continuous (0 : Vec d → ℝ))
  apply is_const_of_fderiv_eq_zero (hs.differentiable (by simp)) _ x y
  intro z
  have hz := norm_clm_le_sum_basisVec_apply (fderiv ℝ f z)
  have he (i : Fin d) : fderiv ℝ f z (basisVec i) = 0 := congrFun (hcoord i) z
  exact norm_eq_zero.mp (le_antisymm (by simpa only [he, norm_zero, Finset.sum_const_zero] using hz)
    (norm_nonneg _))

private theorem integrable_joint_mul_test
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {ν : Measure X} [SFinite ν] {μ : Measure Ω} [SFinite μ]
    {f : Ω → ℝ} {g : X → Ω → ℝ} {v : X → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ x, MemLp (g x) 2 μ) {B : ℝ}
    (hB : ∀ x, (∫ ω, g x ω ^ 2 ∂μ) ≤ B)
    (hj : AEStronglyMeasurable (Function.uncurry g) (ν.prod μ)) (hv : Integrable v ν) :
    Integrable (fun p : X × Ω ↦ v p.1 * (f p.2 * g p.1 p.2)) (ν.prod μ) := by
  have hm := hv.aestronglyMeasurable.comp_fst.mul (hf.aestronglyMeasurable.comp_snd.mul hj)
  apply (integrable_prod_iff hm).2
  refine ⟨Filter.Eventually.of_forall fun x ↦ ((hf.integrable_mul (hg x)).const_mul (v x)), ?_⟩
  let C := ((∫ ω, f ω ^ 2 ∂μ) + B) / 2
  refine (hv.norm.mul_const C).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with x
  have hh : (∫ ω, |f ω * g x ω| ∂μ) ≤ C := by
    have hi := hf.integrable_sq
    have hi' := (hg x).integrable_sq
    calc
      _ ≤ ∫ ω, (f ω ^ 2 + g x ω ^ 2) / 2 ∂μ :=
        integral_mono (hf.integrable_mul (hg x)).abs ((hi.add hi').div_const 2) (fun ω ↦ by
          rw [Pi.mul_apply, abs_mul]
          nlinarith only [sq_nonneg (|f ω| - |g x ω|), sq_abs (f ω), sq_abs (g x ω)])
      _ = ((∫ ω, f ω ^ 2 ∂μ) + ∫ ω, g x ω ^ 2 ∂μ) / 2 := by rw [integral_div, integral_add hi hi']
      _ ≤ C := by unfold C; linarith only [hB x]
  change ‖∫ ω, ‖v x * (f ω * g x ω)‖ ∂μ‖ ≤ ‖v x‖ * C
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
  simp_rw [Real.norm_eq_abs, abs_mul (v x)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

/-- The expected matrix product of a stationary field at two points is
constant when its columns are curl-free and its transpose is divergence-free.
The reversal hypothesis records the two-point consequence of stationarity. -/
theorem integral_matrix_mul_eq_of_curl_div_transpose [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (W : Vec d → Ω → Mat d)
    (hj : ∀ i j, AEStronglyMeasurable (fun p : Vec d × Ω ↦ W p.1 p.2 i j) (volume.prod μ))
    (h₂ : ∀ x i j, MemLp (fun ω ↦ W x ω i j) 2 μ)
    (h₂bound : ∀ i j, ∃ B : ℝ, ∀ x, (∫ ω, W x ω i j ^ 2 ∂μ) ≤ B)
    (hrev : ∀ x i j a b, (∫ ω, W 0 ω i j * W x ω a b ∂μ) =
      ∫ ω, W (-x) ω i j * W 0 ω a b ∂μ)
    (hcurl : ∀ᵐ ω ∂μ, ∀ (i k l : Fin d) (ψ : Vec d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, W x ω i l * euclideanCoordDeriv k ψ x) =
        ∫ x, W x ω k l * euclideanCoordDeriv i ψ x)
    (hdiv : ∀ᵐ ω ∂μ, ∀ (i : Fin d) (ψ : Vec d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∑ a, ∫ x, W x ω i a * euclideanCoordDeriv a ψ x) = 0)
    (hC : ∀ i j : Fin d, Continuous (fun x ↦ ∫ ω, (W 0 ω * W x ω) i j ∂μ))
    (x : Vec d) (i j : Fin d) :
    (∫ ω, (W 0 ω * W x ω) i j ∂μ) = ∫ ω, (W 0 ω * W 0 ω) i j ∂μ := by
  let C (x : Vec d) := ∫ ω, (W 0 ω * W x ω) i j ∂μ
  have move (a b c e k : Fin d) (ψ : Vec d → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hc : HasCompactSupport ψ) :
      let I (x : Vec d) := (∫ ω, W 0 ω a b * W x ω c e ∂μ) * euclideanCoordDeriv k ψ x
      let J (ω : Ω) := W 0 ω a b * ∫ x, W x ω c e * euclideanCoordDeriv k ψ x
      Integrable I ∧ Integrable J μ ∧ (∫ x, I x) = ∫ ω, J ω ∂μ := by
    intro I J
    let v := euclideanCoordDeriv k ψ
    obtain ⟨B, hB⟩ := h₂bound c e
    have hv : Integrable v (volume : Measure (Vec d)) :=
      (contDiff_euclideanCoordDeriv hs k).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_euclideanCoordDeriv hc k)
    have hprod := integrable_joint_mul_test (f := fun ω ↦ W 0 ω a b)
      (g := fun y ω ↦ W y ω c e) (v := v) (h₂ 0 a b) (fun y ↦ h₂ y c e) hB (hj c e) hv
    have hI (y : Vec d) : (∫ ω, v y * (W 0 ω a b * W y ω c e) ∂μ) = I y := by
      dsimp only [I, v]
      rw [integral_const_mul, mul_comm]
    have hJ (ω : Ω) : (∫ y, v y * (W 0 ω a b * W y ω c e)) = J ω := by
      change _ = W 0 ω a b * ∫ y, W y ω c e * v y
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hI] using hprod.integral_prod_left
    · simpa only [hJ] using hprod.integral_prod_right
    · simpa only [hI, hJ] using integral_integral_swap
        (f := fun y ω ↦ v y * (W 0 ω a b * W y ω c e)) hprod
  apply eq_of_integral_mul_coordDeriv_eq_zero (hC i j) _ x 0
  intro l φ hφ hc
  let ψ := fun y ↦ φ (-y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp contDiff_id.neg
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg _)
  have hψd (a : Fin d) (y : Vec d) : euclideanCoordDeriv a φ (-y) = -euclideanCoordDeriv a ψ y := by
    let N := -(ContinuousLinearMap.id ℝ (Vec d))
    have hd : HasFDerivAt ψ ((fderiv ℝ φ (-y)).comp N) y :=
      ((hφ.differentiable (by simp)) (-y)).hasFDerivAt.comp y N.hasFDerivAt
    simp only [euclideanCoordDeriv, hd.fderiv, ContinuousLinearMap.comp_apply, N,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, neg_neg]
  change (∫ y, C y * euclideanCoordDeriv l φ y) = 0
  have hsplit (y : Vec d) : C y = ∑ a, ∫ ω, W 0 ω i a * W y ω a j ∂μ := by
    simp only [C, Matrix.mul_apply]
    exact integral_finsetSum _ fun a _ ↦ (h₂ 0 i a).integrable_mul (h₂ y a j)
  simp_rw [hsplit, Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ ↦ (move i a a j l φ hφ hc).1)]
  have he (a : Fin d) : (∫ y, (∫ ω, W 0 ω i a * W y ω a j ∂μ) * euclideanCoordDeriv l φ y) =
      -(∫ ω, W 0 ω l j * (∫ y, W y ω i a * euclideanCoordDeriv a ψ y) ∂μ) := by
    calc
      _ = ∫ ω, W 0 ω i a * (∫ y, W y ω a j * euclideanCoordDeriv l φ y) ∂μ :=
        (move i a a j l φ hφ hc).2.2
      _ = ∫ ω, W 0 ω i a * (∫ y, W y ω l j * euclideanCoordDeriv a φ y) ∂μ :=
        integral_congr_ae (hcurl.mono fun ω h ↦ congrArg (W 0 ω i a * ·) (h a l j φ hφ hc))
      _ = ∫ y, (∫ ω, W (-y) ω i a * W 0 ω l j ∂μ) * euclideanCoordDeriv a φ y := by
        simpa only [hrev] using (move i a l j a φ hφ hc).2.2.symm
      _ = -(∫ y, (∫ ω, W 0 ω l j * W y ω i a ∂μ) * euclideanCoordDeriv a ψ y) := by
        rw [← integral_neg_eq_self, ← integral_neg]
        apply integral_congr_ae
        filter_upwards with y
        rw [neg_neg, hψd]
        have hprod : (∫ ω, W y ω i a * W 0 ω l j ∂μ) =
            ∫ ω, W 0 ω l j * W y ω i a ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [hprod, mul_neg]
      _ = _ := congrArg Neg.neg (move l j i a a ψ hψ hψc).2.2
  simp_rw [he]
  rw [Finset.sum_neg_distrib, neg_eq_zero,
    ← integral_finsetSum _ (fun a _ ↦ (move l j i a a ψ hψ hψc).2.1)]
  apply integral_eq_zero_of_ae
  filter_upwards [hdiv] with ω h
  rw [← Finset.mul_sum, h i ψ hψ hψc, mul_zero]
  rfl

end AZCondensed.Fresh.Covariance
