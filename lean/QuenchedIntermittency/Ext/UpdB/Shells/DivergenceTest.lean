module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Testing a bounded divergence potential with a compactly supported C¹ function

Step A2 uses a cutoff times an entry of a shell field as the test. Smoothing
the test extends the distributional identity to this regularity.
-/

public section

open MeasureTheory Filter Topology Homogenization
open ContinuousLinearMap
open scoped Convolution Pointwise

namespace QuenchedIntermittency

private theorem divTest_pairing_tendsto {d : ℕ} (β : ℕ → ContDiffBump (0 : Vec d))
    (hβ : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0)) (hr : ∀ n, (β n).rOut ≤ 1)
    {f u : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ᵐ x ∂volume, |f x| ≤ A)
    (hu : Continuous u) (huc : HasCompactSupport u) :
    Tendsto (fun n ↦ ∫ x, f x *
      (((β n).normed volume) ⋆[lsmul ℝ ℝ, volume] u) x) atTop (𝓝 (∫ x, f x * u x)) := by
  let V (n : ℕ) := ((β n).normed volume) ⋆[lsmul ℝ ℝ, volume] u
  let K := tsupport u + Metric.closedBall (0 : Vec d) 1
  have hK : IsCompact K := huc.isCompact.add (isCompact_closedBall _ _)
  have hc (n : ℕ) : Continuous (V n) := (β n).hasCompactSupport_normed.continuous_convolution_left
    _ (β n).continuous_normed hu.locallyIntegrable
  obtain ⟨B, hB⟩ := huc.isCompact.exists_bound_of_continuousOn hu.continuousOn
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have huC (x : Vec d) : ‖u x‖ ≤ C := by
    by_cases hx : x ∈ tsupport u
    · exact (hB x hx).trans (le_max_left _ _)
    · simpa only [image_eq_zero_of_notMem_tsupport hx, norm_zero] using hC
  have hvC (n : ℕ) (x : Vec d) : ‖V n x‖ ≤ C := by
    change ‖(((β n).normed volume) ⋆[lsmul ℝ ℝ, volume] u) x‖ ≤ _
    rw [convolution_lsmul]
    calc
      _ ≤ ∫ y, C * (β n).normed volume y := by
        refine norm_integral_le_of_norm_le ((β n).integrable_normed.const_mul C)
          (ae_of_all _ fun y ↦ ?_)
        rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg ((β n).nonneg_normed y)]
        simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (huC (x - y)) ((β n).nonneg_normed y)
      _ = C := by rw [integral_const_mul, (β n).integral_normed, mul_one]
  have hs (n : ℕ) : Function.support (V n) ⊆ K := by
    refine (support_convolution_subset_swap (lsmul ℝ ℝ)).trans (Set.add_subset_add subset_closure ?_)
    rw [(β n).support_normed_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hr n))
  refine tendsto_integral_of_dominated_convergence (K.indicator fun _ ↦ A * C)
    (fun n ↦ hf.mul (hc n).aestronglyMeasurable) ?_ ?_ ?_
  · rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  · intro n
    filter_upwards [hfA] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul hx (hvC n x) (norm_nonneg _) hA
    · change ‖f x * V n x‖ ≤ _
      rw [Set.indicator_of_notMem hxK, Function.notMem_support.mp (fun h ↦ hxK (hs n h)),
        mul_zero, norm_zero]
  · exact ae_of_all _ fun x ↦
      (ContDiffBump.convolution_tendsto_right_of_continuous hβ hu x).const_mul (f x)

/-- A bounded divergence potential can be tested against compactly supported
`C¹` functions. -/
theorem divForm_test_contDiff_one {d : ℕ} {f : Vec d → ℝ} {T : Fin d → Vec d → ℝ}
    (hf : Continuous f) (hT : ∀ c, AEStronglyMeasurable (T c) volume)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∀ x, |f x| ≤ A) (hTB : ∀ c, ∀ᵐ x ∂volume, |T c x| ≤ B)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f x * φ x) = -∑ c, ∫ x, T c x * fderiv ℝ φ x (Pi.single c 1))
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, f x * φ x) = -∑ c, ∫ x, T c x * fderiv ℝ φ x (Pi.single c 1) := by
  let β (n : ℕ) : ContDiffBump (0 : Vec d) :=
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
      inv_strictAnti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hr (n : ℕ) : (β n).rOut ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hβ : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let K (n : ℕ) := (β n).normed volume
  let V (n : ℕ) := (K n) ⋆[lsmul ℝ ℝ, volume] φ
  have hV (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (V n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
      hφ.continuous.locallyIntegrable
  have hVc (n : ℕ) : HasCompactSupport (V n) :=
    (β n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc
  have hD (n : ℕ) (c : Fin d) (x : Vec d) :
      fderiv ℝ (V n) x (Pi.single c 1) =
        ((K n) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ fderiv ℝ φ y (Pi.single c 1))) x := by
    rw [(hc.hasFDerivAt_convolution_right _ (β n).continuous_normed.locallyIntegrable hφ x).fderiv]
    exact convolution_precompR_apply _ (β n).continuous_normed.locallyIntegrable
      (hc.fderiv ℝ) (hφ.continuous_fderiv (by norm_num)) x _
  have hleft := divTest_pairing_tendsto β hβ hr hf.aestronglyMeasurable hA
    (ae_of_all _ hfA) hφ.continuous hc
  have hright := (tendsto_finsetSum Finset.univ fun c (_ : c ∈ Finset.univ) ↦
    divTest_pairing_tendsto β hβ hr (hT c) hB (hTB c)
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hc.fderiv_apply ℝ (Pi.single c 1))).neg
  exact tendsto_nhds_unique hleft (hright.congr fun n ↦ by
    rw [hdiv (V n) (hV n) (hVc n)]
    simp_rw [hD]
    rfl)

end QuenchedIntermittency
