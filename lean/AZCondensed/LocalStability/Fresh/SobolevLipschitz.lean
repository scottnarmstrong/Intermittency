module

public import Homogenization.Sobolev.W1p.Definitions
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.W1p.ConvexApproxSmoothing.Convergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Pointwise difference control for bounded weak gradients

Convex smoothing preserves the essential bound of each coordinate of the
weak gradient. Passing to an almost everywhere convergent subsequence gives
the bound along almost every pair of points.
-/

public section

open Homogenization MeasureTheory Filter
open scoped ENNReal Convolution Topology

namespace AZCondensed.LocalStability

variable {d : ℕ}

private theorem fresh_smooth_bound {U : Set (Vec d)} (hU : MeasurableSet U)
    {u : Vec d → ℝ} (hu : MemLp u ⊤ (volume.restrict U))
    (x₀ : Vec d) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (x : Vec d) {B : ℝ} (hB : 0 ≤ B)
    (hb : eLpNorm u ⊤ (volume.restrict U) ≤ ENNReal.ofReal B) :
    ‖convexApproxSmoothRepresentative U unitConvexApproxKernel u x₀ r ε x‖ ≤ B := by
  let ρ := scaledConvexApproxKernel (unitConvexApproxKernel (d := d)) (ε * r)
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hεr : 0 < ε * r := mul_pos hε hr
  have hρi : Integrable ρ volume := integrable_scaledConvexApproxKernel hρ hεr
  have hρn : ∀ z, 0 ≤ ρ z := scaledConvexApproxKernel_nonneg hρ hεr
  have hρnorm : eLpNorm ρ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm hρi.aestronglyMeasurable]
    simp_rw [Real.enorm_of_nonneg (hρn _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (Filter.Eventually.of_forall hρn)]
    change ENNReal.ofReal (∫ y, scaledConvexApproxKernel unitConvexApproxKernel (ε * r) y) = 1
    rw [integral_scaledConvexApproxKernel hρ hεr, ENNReal.ofReal_one]
  have hUmem := (memLp_indicator_iff_restrict hU).2 hu
  have hc := MeasureTheory.enorm_convolution_le
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (p := 1) (q := ⊤)
    hρi.aestronglyMeasurable hUmem.aestronglyMeasurable ((1 - ε) • x + ε • x₀)
  rw [hρnorm, eLpNorm_indicator_eq_eLpNorm_restrict hU,
    ← ofReal_norm (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ),
    ContinuousLinearMap.opNorm_lsmul, ENNReal.ofReal_one, one_mul, one_mul] at hc
  change ‖convexApproxSmoothRepresentative U unitConvexApproxKernel u x₀ r ε x‖ₑ ≤ _ at hc
  have hh : ‖convexApproxSmoothRepresentative U unitConvexApproxKernel u x₀ r ε x‖ₑ ≤
      ENNReal.ofReal B := hc.trans hb
  simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

private theorem fresh_opNorm_le {L : Vec d →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖L (basisVec i)‖ ≤ B) : ‖L‖ ≤ d * B := by
  refine L.opNorm_le_bound (by positivity) ?_
  intro x
  have hx : L x = ∑ i : Fin d, x i • L (basisVec i) := by
    calc
      L x = ∑ i : Fin d, x i • L (fun j => if i = j then 1 else 0) := by
        simpa using (LinearMap.pi_apply_eq_sum_univ (f := L.toLinearMap) x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        funext j
        simp [basisVec_apply, eq_comm]
  rw [hx]
  calc
    ‖∑ i : Fin d, x i • L (basisVec i)‖ ≤ ∑ i : Fin d, ‖x i • L (basisVec i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = d * B * ‖x‖ := by simp; ring

/-- An essentially bounded weak gradient on a bounded open convex domain
controls the difference of the function at almost every pair of points. -/
theorem ae_ae_norm_sub_le_of_weak_gradient_bound {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) (u : W1pFunction U ⊤)
    {B : ℝ} (hB : 0 ≤ B)
    (hgrad : ∀ i, eLpNorm (fun x ↦ u.grad x i) ⊤ (volume.restrict U) ≤ ENNReal.ofReal B) :
    ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U,
      ‖u x - u y‖ ≤ (d * B) * ‖x - y‖ := by
  let μ : Measure (Vec d) := volume.restrict U
  have : IsFiniteMeasure μ := hU.isFiniteMeasure_restrict_volume
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hballR⟩ := Metric.mem_nhds_iff.mp (hU.isOpen.mem_nhds hx₀)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hball : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (show r < R by dsimp [r]; linarith)).trans hballR
  let ε (n : ℕ) := unitConvexApproxScale (n + 1)
  have hεp (n : ℕ) : 0 < ε n := by dsimp [ε, unitConvexApproxScale]; positivity
  have hεl (n : ℕ) : ε n < 1 := by
    dsimp [ε, unitConvexApproxScale]
    apply (div_lt_one (by positivity)).2
    push_cast
    linarith
  let ρ := unitConvexApproxKernel (d := d)
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  let v (n : ℕ) := convexApproxSmoothRepresentative U ρ u.toFun x₀ r (ε n)
  have hsm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet hρ le_top u.memLp (x0 := x₀) hr (hεp n)
  have hderiv (n : ℕ) (i : Fin d) : Set.EqOn
      (fun x ↦ fderiv ℝ (v n) x (basisVec i))
      (fun x ↦ (1 - ε n) * convexApproxSmoothRepresentative U ρ (fun y ↦ u.grad y i)
        x₀ r (ε n) x) U := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d)))
      (ae_eq_fderiv_convexApproxSmoothRepresentative_apply_basisVec hU hρ le_top
        u.memLp (u.gradMemLp i) (u.hasWeakGradient i) hball hr (hεp n) (hεl n))
      hU.isOpen
    · exact ((hsm n).continuous_fderiv (by simp)).clm_apply continuous_const |>.continuousOn
    · exact (continuous_const.mul
        (contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet hρ le_top
          (u.gradMemLp i) (x0 := x₀) hr (hεp n)).continuous).continuousOn
  have hv (n : ℕ) (x y : Vec d) (hx : x ∈ U) (hy : y ∈ U) :
      ‖v n x - v n y‖ ≤ (d * B) * ‖x - y‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hsm n).differentiable (by simp) z) _ hU.convex hy hx
    intro z hz
    refine fresh_opNorm_le hB fun i ↦ ?_
    have he := hderiv n i hz
    change fderiv ℝ (v n) z (basisVec i) = _ at he
    rw [he, norm_mul, Real.norm_of_nonneg (by linarith [hεl n])]
    exact (mul_le_mul_of_nonneg_left
      (fresh_smooth_bound hU.isOpen.measurableSet (u.gradMemLp i) x₀ hr (hεp n) z hB
        (hgrad i)) (by linarith [hεl n])).trans (by nlinarith [hεp n])
  have htε : Tendsto ε atTop (𝓝 0) :=
    tendsto_unitConvexApproxScale_zero.comp (tendsto_add_atTop_nat 1)
  have hu₁ : MemLp u.toFun 1 μ := u.memLp.mono_exponent le_top
  have ht := tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_memLpOn
    hU hρ le_rfl ENNReal.one_ne_top hu₁ hball hr htε
    (Eventually.of_forall hεp) (Eventually.of_forall hεl)
  have hnorm (n : ℕ) : eLpNorm (v n - u.toFun) 1 μ =
      eLpNorm (fun x ↦ convexApproxSmoothing ρ u.toFun x₀ r (ε n) x - u x) 1 μ := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    change convexApproxSmoothRepresentative U ρ u.toFun x₀ r (ε n) x - u.toFun x = _
    rw [convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem hU hρ hx hball hr
      (hεp n) (hεl n)]
  have ht' : Tendsto (fun n ↦ eLpNorm (v n - u.toFun) 1 μ) atTop (𝓝 0) := by
    simpa only [hnorm] using ht
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht').exists_seq_tendsto_ae
  filter_upwards [hs, ae_restrict_mem hU.isOpen.measurableSet] with x hxs hx
  filter_upwards [hs, ae_restrict_mem hU.isOpen.measurableSet] with y hys hy
  exact le_of_tendsto (hxs.sub hys).norm (Eventually.of_forall fun n ↦ hv (s n) x y hx hy)

end AZCondensed.LocalStability
