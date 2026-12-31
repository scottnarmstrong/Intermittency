module

public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorGrad
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderKernelL1

/-! # The interior first derivative bound for a harmonic function

The reproducing convolution proof uses the same radial kernel as the interior
Hessian estimate in Algsuperdiff.
-/

public section

namespace AZCondensed.Prelim

open MeasureTheory Metric Set InnerProductSpace Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder Homogenization.Book.Ch01
open scoped ENNReal Convolution Topology

variable {d : ℕ}

private theorem exists_kernel_gradient_bound (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : (EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ (radialKernel d) z‖ ≤ B := by
  have hc : Continuous (fderiv ℝ (radialKernel d)) :=
    (radialKernel_contDiff (d := d) (n := 2)).continuous_fderiv (by norm_num)
  have hs : HasCompactSupport (fun z : (EuclideanSpace ℝ (Fin d)) ↦ ‖fderiv ℝ (radialKernel d) z‖) :=
    ((radialKernel_hasCompactSupport d).fderiv ℝ).norm
  obtain ⟨B, hB⟩ := hc.norm.bounded_above_of_compact_support hs
  have hB' (z : (EuclideanSpace ℝ (Fin d))) : ‖fderiv ℝ (radialKernel d) z‖ ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB z
  exact ⟨B, (norm_nonneg _).trans (hB' 0), hB'⟩

private theorem gradient_l1_bound [NeZero d] {v : (EuclideanSpace ℝ (Fin d)) → ℝ} (hv : ContDiff ℝ 2 v)
    {x : (EuclideanSpace ℝ (Fin d))} {ε B : ℝ} (hε : 0 < ε) (hB : ∀ z : (EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ (radialKernel d) z‖ ≤ B)
    (hharm : HarmonicOnNhd v (ball x (2 * ε))) :
    ‖fderiv ℝ v x‖ ≤ (ε ^ d)⁻¹ * ε⁻¹ * B *
      ∫ y in ball x (2 * ε), |v y| := by
  let K := radialKernelScaled d ε
  let g := (ball x (2 * ε)).indicator v
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hg : Integrable g :=
    ((hv.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall x (2 * ε))).mono_set ball_subset_closedBall).integrable_indicator
      measurableSet_ball
  have heq : v =ᶠ[𝓝 x] (K ⋆[L, volume] g) := by
    filter_upwards [ball_mem_nhds x hε] with z hz
    have hz' := mem_ball.mp hz
    have hball : ball z ε ⊆ ball x (2 * ε) := ball_subset_ball' (by linarith)
    exact (convolution_radialKernelScaled_indicator_apply hv hε le_rfl hball (hharm.mono hball)).symm
  have hderiv := (radialKernelScaled_hasCompactSupport d hε).hasFDerivAt_convolution_left L
    (radialKernelScaled_contDiff (d := d) (ε := ε) (n := 1)) hg.locallyIntegrable x
  rw [heq.fderiv_eq, hderiv.fderiv, convolution_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hK (z : (EuclideanSpace ℝ (Fin d))) : ‖fderiv ℝ K z‖ ≤ (ε ^ d)⁻¹ * ε⁻¹ * B := by
    rw [show K = radialKernelScaled d ε from rfl, (hasFDerivAt_radialKernelScaled d z).fderiv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hnorm (t : (EuclideanSpace ℝ (Fin d))) :
      ‖(L.precompL (EuclideanSpace ℝ (Fin d))) (fderiv ℝ K t) (g (x - t))‖ = |g (x - t)| * ‖fderiv ℝ K t‖ := by
    have hval : (L.precompL (EuclideanSpace ℝ (Fin d))) (fderiv ℝ K t) (g (x - t)) = g (x - t) • fderiv ℝ K t := by
      ext z
      simp only [L, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
        smul_apply, smul_eq_mul]
      ring
    rw [hval, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, |g (x - t)| * ((ε ^ d)⁻¹ * ε⁻¹ * B) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hg.comp_sub_left x).abs.mul_const _) ?_
      filter_upwards with t
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg _)
    _ = _ := by
      rw [integral_mul_const, integral_sub_left_eq_self (fun y ↦ |g y|) volume x]
      have habs : (fun y ↦ |g y|) = (ball x (2 * ε)).indicator (fun y ↦ |v y|) := by
        funext y
        by_cases hy : y ∈ ball x (2 * ε) <;> simp [g, hy]
      rw [habs, integral_indicator measurableSet_ball]
      ring

/-- Interior pointwise gradient estimate, in the same normalized L² convention
as the Algsuperdiff interior Hessian estimate. -/
theorem exists_harmonic_gradient_l2_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (EuclideanSpace ℝ (Fin d)) → ℝ) (x : (EuclideanSpace ℝ (Fin d))) {r R : ℝ}, 0 < r → r < R →
      HarmonicOnNhd u (ball x R) →
      ‖fderiv ℝ u x‖ ≤ C * r⁻¹ *
        Real.sqrt (meanSquareDeviationOn (euclideanBall (toEuc.symm x) r) (u ∘ toEuc) 0) := by
  obtain ⟨B, hB, hkernel⟩ := exists_kernel_gradient_bound d
  let ω := (volume (ball (0 : (EuclideanSpace ℝ (Fin d))) 1)).toReal
  refine ⟨B * ω * 2 ^ (d + 1), by positivity, ?_⟩
  intro u x r R hr hR hharm
  let χ : ContDiffBump x := ⟨r, (r + R) / 2, hr, by linarith⟩
  let v : (EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦ χ y * u y
  have hts : tsupport (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) ⊆ ball x R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change (r + R) / 2 < R; linarith)
  have hv : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    · exact χ.contDiff.contDiffAt.mul (hharm y (hts hy)).1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [v, hz]
  have hvu (y : (EuclideanSpace ℝ (Fin d))) (hy : y ∈ ball x r) : v y = u y :=
    by simp [v, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have heq (y : (EuclideanSpace ℝ (Fin d))) (hy : y ∈ ball x r) : v =ᶠ[𝓝 y] u :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) (fun z hz ↦ hvu z hz)
  have hh : HarmonicOnNhd v (ball x r) := fun y hy ↦
    (harmonicAt_congr_nhds (heq y hy)).2 (hharm y (ball_subset_ball hR.le hy))
  have hcore := gradient_l1_bound hv (by positivity : 0 < r / 2) hkernel
    (by simpa only [show 2 * (r / 2) = r by ring] using hh)
  rw [show 2 * (r / 2) = r by ring] at hcore
  have hvol : (volume (ball x r)).toReal = r ^ d * ω := by
    rw [Measure.addHaar_ball volume x hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [finrank_euclideanSpace_fin]
  have hvol0 : 0 < (volume (ball x r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hv.continuous.continuousOn
  have hCS := sq_setIntegral_abs_le (ball x r) measurableSet_ball measure_ball_lt_top.ne
    hv.continuous.aestronglyMeasurable (Mf := M) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simpa only [Real.norm_eq_abs] using hM y (ball_subset_closedBall hy))
  let S := meanSquareDeviationOn (euclideanBall (toEuc.symm x) r) (u ∘ toEuc) 0
  have hS : S = (volume (ball x r)).toReal⁻¹ * ∫ z in ball x r, (v z) ^ 2 := by
    dsimp only [S]
    rw [meanSquareDeviationOn_euclideanBall_eq u x hr]
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun y hy ↦ by rw [hvu y hy, sub_zero])
  have hI : (∫ y in ball x r, |v y|) ≤ (volume (ball x r)).toReal * Real.sqrt S := by
    have hS0 : 0 ≤ S := by rw [hS]; positivity
    have hsq : (∫ y in ball x r, |v y|) ^ 2 ≤ ((volume (ball x r)).toReal) ^ 2 * S := by
      refine hCS.trans_eq ?_
      rw [hS]
      field_simp
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (integral_nonneg (fun _ ↦ abs_nonneg _)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvol0.le] at this
    exact this
  rw [← (heq x (mem_ball_self hr)).fderiv_eq]
  calc
    _ ≤ _ := hcore
    _ ≤ ((r / 2) ^ d)⁻¹ * (r / 2)⁻¹ * B * ((volume (ball x r)).toReal * Real.sqrt S) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by
      rw [hvol, div_pow, pow_succ (2 : ℝ)]
      field_simp
      ring

end AZCondensed.Prelim
