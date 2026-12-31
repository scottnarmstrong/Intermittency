module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Convex.Basic
import MatrixChaos.Spectra.TiltUniform.Polydisc
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.MetricSpace.Thickening

/-! Cauchy estimates for the Fréchet derivative and the holomorphic tilt series
(`12-spectra.tex:157–159`). -/

public section

open Set Metric Filter Topology
open scoped NNReal

namespace MatrixChaos.Spectra

/-- Apply the one-variable Cauchy estimate along each complex line of unit tangent. -/
theorem norm_fderiv_le_of_tiltBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ U)
    (hM : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / (r / 2) := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let L (w : ℂ) := x + w • v
  have hmaps : MapsTo L (closedBall 0 r) (closedBall x r) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, show L w - x = w • v from add_sub_cancel_left x _, norm_smul,
      hv, mul_one]
    exact mem_closedBall_zero_iff.mp hw
  have hLd : Differentiable ℂ L := by dsimp only [L]; fun_prop
  have hdisc : DifferentiableOn ℂ (fun w => f (L w)) (closedBall 0 r) :=
    ((hf.mono hball).comp hLd.differentiableOn hmaps)
  have hbd := norm_deriv_le_of_tiltDisc hr hdisc (fun w hw => hM (L w) (hmaps hw))
    (w := 0) (mem_closedBall_self (half_pos hr).le)
  have hL : HasDerivAt L v 0 := by
    simpa only [L, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℂ) x).fun_add ((hasDerivAt_id' (0 : ℂ)).smul_const v)
  have he : L 0 = x := by simp [L]
  have hD : deriv (fun w => f (L w)) 0 = fderiv ℂ f x v :=
    ((hf.differentiableAt (hU.mem_nhds (hball hx))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℂ) hL he.symm).deriv
  rwa [hD] at hbd

/-- A summably bounded series of holomorphic increments is holomorphic on the common open
set. Cauchy's derivative estimate provides uniform convergence of the derivative series locally. -/
theorem differentiableOn_tiltSeries_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {F : ℕ → E → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) {b : ℕ → ℝ} (hb : Summable b)
    (hbound : ∀ n x, x ∈ U → ‖F n x‖ ≤ b n) :
    DifferentiableOn ℂ (fun x => ∑' n, F n x) U := by
  classical
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  let r := R / 3
  have hr : 0 < r := by positivity
  have hball : ball x r ⊆ U := (ball_subset_ball (by dsimp only [r]; linarith)).trans hsub
  have hderiv (y : E) (hy : y ∈ ball x r) (n : ℕ) :
      ‖fderiv ℂ (F n) y‖ ≤ b n / (r / 2) := by
    have hsub' : closedBall y r ⊆ U := by
      intro z hz
      apply hsub
      rw [mem_ball]
      have h := dist_triangle z y x
      linarith only [h, mem_closedBall.mp hz, mem_ball.mp hy, hR,
        show r = R / 3 from rfl]
    exact norm_fderiv_le_of_tiltBall hU (hF n) hr hsub' (fun z hz => hbound n z (hsub' hz))
  have hu : Summable (fun n => b n / (r / 2)) := hb.div_const _
  have hF' := tendstoUniformlyOn_tsum (s := ball x r) hu (fun n y hy => hderiv y hy n)
  have hdiff : ∀ (T : Finset ℕ) (y : E), y ∈ ball x r →
      HasFDerivAt (fun z => ∑ n ∈ T, F n z) (∑ n ∈ T, fderiv ℂ (F n) y) y :=
    fun T _ hy => HasFDerivAt.fun_sum fun n _ =>
      ((hF n).differentiableAt (hU.mem_nhds (hball hy))).hasFDerivAt
  have hlim y (hy : y ∈ ball x r) :
      Tendsto (fun T : Finset ℕ => ∑ n ∈ T, F n y) atTop (𝓝 (∑' n, F n y)) :=
    (Summable.of_norm_bounded hb (fun n => hbound n y (hball hy))).hasSum
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hF' hdiff hlim
    (mem_ball_self hr)).differentiableAt.differentiableWithinAt

/-- Compact subsets of the common domain of holomorphy have a uniform gradient bound. -/
theorem exists_tiltGradient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖fderiv ℂ f x‖ ≤ C := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hB := ((hK.cthickening (r := r)).image_of_continuousOn (hf.continuousOn.mono hsub)).isBounded
  obtain ⟨M, hM⟩ := hB.subset_closedBall (0 : ℂ)
  have hnorm (y : E) (hy : y ∈ cthickening r K) : ‖f y‖ ≤ max M 0 :=
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hM (mem_image_of_mem f hy) :
      ‖f y‖ ≤ M).trans (le_max_left _ _)
  let C : ℝ≥0 := ⟨max M 0 / (r / 2), div_nonneg (le_max_right _ _) (half_pos hr).le⟩
  refine ⟨C, fun x hx => ?_⟩
  have hball := closedBall_subset_cthickening hx r
  exact norm_fderiv_le_of_tiltBall hU hf hr (hball.trans hsub) (fun y hy => hnorm y (hball hy))

/-- The uniform gradient controls the real masses along segments of a compact convex
parameter set, including the real copy of a rate sublevel. -/
theorem exists_tiltMass_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hC : Convex ℝ K)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun z => (f z).re) K := by
  obtain ⟨C, hbound⟩ := exists_tiltGradient_bound hU hK hKU hf
  have H := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz => hf.differentiableAt (hU.mem_nhds (hKU hz)))
    (fun z hz => NNReal.coe_le_coe.mp (hbound z hz)) hC
  refine ⟨C, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  exact ((RCLike.lipschitzWith_re (K := ℂ)).dist_le_mul (f x) (f y)).trans (by
    simpa only [NNReal.coe_one, one_mul] using H.dist_le_mul x hx y hy)

end MatrixChaos.Spectra
