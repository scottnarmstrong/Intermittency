module

public import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Exports.HomogenizationP3

/-!
# Products of bounded `H¹₀` and bounded `H¹` functions (Step 1 of Proposition 4.4(d), 07:48)

On a bounded open convex domain, `v ∈ H¹₀ ∩ L^∞` and `w ∈ H¹ ∩ L^∞` have `v w ∈ H¹₀`, with the
product-rule gradient. The proof composes the smooth approximants of `v` with a bounded smooth
truncation, multiplies by `w`, and uses that `H¹₀` is closed under limits in `H¹`. No continuity
of `v` is needed.
-/

public section

open MeasureTheory Homogenization Filter
open scoped ENNReal Topology

namespace LagrangianIntermittency.Sobolev

variable {d : ℕ} {U : Set (Vec d)}

/-- A smooth, bounded, globally Lipschitz function which is the identity near `[-B, B]`. -/
private theorem ljsq_exists_truncation (B : ℝ) (hB : 0 ≤ B) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ G 0 = 0 ∧ (∀ t, |t| ≤ B → G t = t) ∧
      (∀ t, |t| ≤ B → deriv G t = 1) ∧ ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ (∀ t, |G t| ≤ M) ∧
        ∀ t, |deriv G t| ≤ K := by
  let χ : ContDiffBump (0 : ℝ) := ⟨B + 1, B + 2, by linarith, by linarith⟩
  let G : ℝ → ℝ := fun t ↦ χ t * t
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := χ.contDiff.mul contDiff_id
  have hGc : HasCompactSupport G := χ.hasCompactSupport.mul_right
  have hid : ∀ t : ℝ, |t| < B + 1 → G =ᶠ[𝓝 t] id := by
    intro t ht
    have hmem : Metric.ball (0 : ℝ) (B + 1) ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (by simpa using ht)
    filter_upwards [hmem] with s hs
    have : χ s = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
    simp [G, this]
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuous hG.continuous
  obtain ⟨K, hK⟩ := hGc.deriv.exists_bound_of_continuous
    (hG.continuous_deriv (by exact_mod_cast le_top))
  refine ⟨G, hG, by simp [G], fun t ht ↦ (hid t (by linarith)).eq_of_nhds, fun t ht ↦ ?_,
    M, K, (norm_nonneg _).trans (hM 0), (norm_nonneg _).trans (hK 0), hM, hK⟩
  rw [(hid t (by linarith)).deriv_eq, deriv_id]

/-- An `H¹` function whose values lie in `H¹₀` is itself (with its gradient) an `H10Function`. -/
private theorem ljsq_h10_of_memH10 (hU : IsOpenBoundedConvexDomain U) (f : H1Function U)
    (hf : MemH10 U f.toFun) : ∃ z : H10Function U, z.toH1Function = f := by
  obtain ⟨W, hW⟩ := hf
  have hg : W.toH1Function.grad =ᵐ[volume.restrict U] f.grad :=
    h1grad_ae_eq_of_toFun_ae_eq hU.isOpen (.of_forall fun x ↦ congrFun hW x)
  refine ⟨⟨f, W.approx, W.approx_smooth, W.approx_hasCompactSupport, W.approx_support_subset,
    hW ▸ W.tendsto_approx, fun i ↦ (W.tendsto_approx_grad i).congr fun n ↦ ?_⟩, rfl⟩
  refine eLpNorm_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx]

/-- Replacing the values and the gradient of an `H10Function` by a.e. equal ones: if `f ∈ H¹` agrees
a.e. with `w ∈ H¹₀`, then `f` itself is an `H10Function`. -/
theorem ljsq_h10_of_ae_eq (hU : IsOpenBoundedConvexDomain U) (f : H1Function U)
    (w : H10Function U) (h : f.toFun =ᵐ[volume.restrict U] w.toH1Function.toFun) :
    ∃ z : H10Function U, z.toH1Function = f :=
  ljsq_h10_of_memH10 hU f (memH10_of_ae_eq_h10 hU f w h)

/-- **Product rule in `H¹₀`.** The product of `v ∈ H¹₀(U) ∩ L^∞` and `w ∈ H¹(U) ∩ L^∞` is in
`H¹₀(U)`, with gradient `w ∇v + v ∇w`. -/
theorem ljsq_exists_h10_mul (hU : IsOpenBoundedConvexDomain U) (v : H10Function U)
    (w : H1Function U) {B C : ℝ} (hv : ∀ᵐ x ∂volume.restrict U, |v.toH1Function.toFun x| ≤ B)
    (hw : ∀ᵐ x ∂volume.restrict U, |w.toFun x| ≤ C) :
    ∃ z : H10Function U, z.toH1Function.toFun = (fun x ↦ v.toH1Function.toFun x * w.toFun x) ∧
      z.toH1Function.grad =
        fun x ↦ w.toFun x • v.toH1Function.grad x + v.toH1Function.toFun x • w.grad x := by
  have : IsFiniteMeasure (volume.restrict U) :=
    hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  set μ := volume.restrict U with hμ
  set V : Vec d → ℝ := v.toH1Function.toFun with hV
  set B' := max B 0 with hB'
  set C' := max C 0 with hC'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hvB : ∀ᵐ x ∂μ, |V x| ≤ B' := hv.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hwC : ∀ᵐ x ∂μ, |w.toFun x| ≤ C' := hw.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hVm : AEStronglyMeasurable V μ := v.toH1Function.memL2.aestronglyMeasurable
  have hwm : AEStronglyMeasurable w.toFun μ := w.memL2.aestronglyMeasurable
  -- the limit `v w`, as an `L²` function with `L²` gradient
  have hf2 : MemLp (fun x ↦ V x * w.toFun x) 2 μ := by
    refine w.memL2.of_le_mul (c := B') (hVm.mul hwm) (hvB.mono fun x hx ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hg2 : ∀ i, MemLp (fun x ↦ w.toFun x * v.toH1Function.grad x i + V x * w.grad x i) 2 μ := by
    intro i
    refine MemLp.add ?_ ?_
    · refine (v.toH1Function.gradMemL2 i).of_le_mul (c := C')
        (hwm.mul (v.toH1Function.gradMemL2 i).aestronglyMeasurable) (hwC.mono fun x hx ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · refine (w.gradMemL2 i).of_le_mul (c := B')
        (hVm.mul (w.gradMemL2 i).aestronglyMeasurable) (hvB.mono fun x hx ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  -- a.e. convergent subsequence of the smooth approximants of `v`
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (p := 2)
    (f := v.approx) (g := V) two_ne_zero v.tendsto_approx).exists_seq_tendsto_ae
  obtain ⟨G, hG, hG0, hGid, hGd, M, K, hM0, hK0, hGM, hGK⟩ := ljsq_exists_truncation B' hB0
  have hGdiff : Differentiable ℝ G := hG.differentiable (by simp)
  have hGd_cont : Continuous (deriv G) := hG.continuous_deriv (by exact_mod_cast le_top)
  set a : ℕ → Vec d → ℝ := fun n ↦ v.approx (k n) with ha
  have has : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n) := fun n ↦ v.approx_smooth _
  have hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (G ∘ a n) := fun n ↦ hG.comp (has n)
  have hφc : ∀ n, HasCompactSupport (G ∘ a n) := fun n ↦
    (v.approx_hasCompactSupport (k n)).comp_left hG0
  have hφU : ∀ n, tsupport (G ∘ a n) ⊆ U := fun n ↦
    (tsupport_comp_subset hG0 _).trans (v.approx_support_subset (k n))
  set F : ℕ → H1Function U := fun n ↦ w.mulContDiffHasCompactSupport (hφs n) (hφc n) with hF
  have hFfun : ∀ n x, (F n).toFun x = G (a n x) * w.toFun x := fun n x ↦ by simp [F]
  have hFgrad : ∀ n x i, (F n).grad x i = G (a n x) * w.grad x i +
      w.toFun x * (deriv G (a n x) * fderiv ℝ (a n) x (basisVec i)) := by
    intro n x i
    have h := fderiv_comp_basisVec (G := G) (w := a n) (x := x) (i := i) (hGdiff _)
      ((has n).differentiable (by simp) x)
    simp only [F, H1Function.mulContDiffHasCompactSupport_grad, Function.comp_apply]
    rw [← h]
    rfl
  have hFmem : ∀ n, MemH10 U (F n).toFun := by
    intro n
    have h := memH10_mul_of_contDiff_hasCompactSupport hU (hφs n) (hφc n) (hφU n) w.memH1
    have e : (F n).toFun = fun x ↦ (G ∘ a n) x * w.toFun x := funext fun x ↦ hFfun n x
    rwa [e]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G (a n x)) atTop (𝓝 (V x)) ∧
      Tendsto (fun n ↦ deriv G (a n x)) atTop (𝓝 1) := by
    filter_upwards [hae, hvB] with x hx hxB
    have h1 := (hG.continuous.tendsto (V x)).comp hx
    have h2 := (hGd_cont.tendsto (V x)).comp hx
    rw [hGid _ hxB] at h1
    rw [hGd _ hxB] at h2
    exact ⟨h1, h2⟩
  have ham : ∀ n, AEStronglyMeasurable (a n) μ := fun n ↦
    (has n).continuous.aestronglyMeasurable
  -- values
  have hfun : Tendsto (fun n ↦ eLpNorm (fun x ↦ V x * w.toFun x - (F n).toFun x) 2 μ)
      atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_two_of_tendsto_ae_of_dominated (μ := μ)
      (f := fun n x ↦ V x * w.toFun x - (F n).toFun x) (g := fun _ ↦ 0)
      (h := fun x ↦ (B' + M) * ‖w.toFun x‖)
      (fun n ↦ hf2.aestronglyMeasurable.sub (F n).memL2.aestronglyMeasurable) MemLp.zero
      (w.memL2.norm.const_mul _) (fun n ↦ hvB.mono fun x hx ↦ ?_) (hlim.mono fun x hx ↦ ?_)
    · simpa using h
    · rw [hFfun, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      exact add_le_add hx (hGM _)
    · have := ((tendsto_const_nhds (x := V x)).sub hx.1).mul_const (w.toFun x)
      simpa [hFfun, sub_mul] using this
  -- gradients
  have hgrad : ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦
      w.toFun x * v.toH1Function.grad x i + V x * w.grad x i - (F n).grad x i) 2 μ)
      atTop (𝓝 0) := by
    intro i
    set Dv : Vec d → ℝ := fun x ↦ v.toH1Function.grad x i with hDv
    set Dw : Vec d → ℝ := fun x ↦ w.grad x i with hDw
    set Da : ℕ → Vec d → ℝ := fun n x ↦ fderiv ℝ (a n) x (basisVec i) with hDa
    have hDv2 : MemLp Dv 2 μ := v.toH1Function.gradMemL2 i
    have hDw2 : MemLp Dw 2 μ := w.gradMemL2 i
    have hDam : ∀ n, AEStronglyMeasurable (Da n) μ := fun n ↦
      (((has n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
    set r : ℕ → Vec d → ℝ := fun n x ↦ w.toFun x * deriv G (a n x) * (Dv x - Da n x) with hr
    set e : ℕ → Vec d → ℝ := fun n x ↦ (V x - G (a n x)) * Dw x +
      w.toFun x * (1 - deriv G (a n x)) * Dv x with he
    have hGm : ∀ n, AEStronglyMeasurable (fun x ↦ G (a n x)) μ := fun n ↦
      hG.continuous.comp_aestronglyMeasurable (ham n)
    have hGdm : ∀ n, AEStronglyMeasurable (fun x ↦ deriv G (a n x)) μ := fun n ↦
      hGd_cont.comp_aestronglyMeasurable (ham n)
    have hem : ∀ n, AEStronglyMeasurable (e n) μ := fun n ↦
      ((hVm.sub (hGm n)).mul hDw2.aestronglyMeasurable).add
        ((hwm.mul (aestronglyMeasurable_const.sub (hGdm n))).mul hDv2.aestronglyMeasurable)
    have hrm : ∀ n, AEStronglyMeasurable (r n) μ := fun n ↦
      (hwm.mul (hGdm n)).mul (hDv2.aestronglyMeasurable.sub (hDam n))
    have he0 : Tendsto (fun n ↦ eLpNorm (e n) 2 μ) atTop (𝓝 0) := by
      have h := tendsto_eLpNorm_two_of_tendsto_ae_of_dominated (μ := μ) (f := e) (g := fun _ ↦ 0)
        (h := fun x ↦ (B' + M) * ‖Dw x‖ + C' * (1 + K) * ‖Dv x‖) hem MemLp.zero
        ((hDw2.norm.const_mul _).add (hDv2.norm.const_mul _))
        (fun n ↦ ?_) (hlim.mono fun x hx ↦ ?_)
      · simpa using h
      · filter_upwards [hvB, hwC] with x hx hx'
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add hx (hGM _))) (norm_nonneg _)
        · rw [norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_right (mul_le_mul hx' ?_ (norm_nonneg _) hC0) (norm_nonneg _)
          exact (norm_sub_le _ _).trans (add_le_add (by simp) (hGK _))
      · have h1 := ((tendsto_const_nhds (x := V x)).sub hx.1).mul_const (Dw x)
        have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hx.2).const_mul
          (w.toFun x)).mul_const (Dv x)
        simpa [he] using h1.add h2
    have hr0 : Tendsto (fun n ↦ eLpNorm (r n) 2 μ) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n ↦ eLpNorm (fun x ↦ Da n x - Dv x) 2 μ) atTop (𝓝 0) :=
        (v.tendsto_approx_grad i).comp hk.tendsto_atTop
      have hbase' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C' * K)) hbase
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hbase'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase'
        (fun _ ↦ zero_le) fun n ↦ eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hrm n) ?_ 2
      filter_upwards [hwC] with x hx
      rw [hr, norm_mul, norm_mul, norm_sub_rev (Da n x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx (hGK _) (norm_nonneg _) hC0) (norm_nonneg _)
    have hsum := he0.add hr0
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    have heq : (fun x ↦ w.toFun x * v.toH1Function.grad x i + V x * w.grad x i - (F n).grad x i)
        = e n + r n := by
      funext x
      simp only [Pi.add_apply, he, hr, hDv, hDw, hDa, hFgrad]
      ring
    rw [heq]
    exact eLpNorm_add_le one_le_two
  -- the limit is `H¹`, hence in `H¹₀`
  have hweak : HasWeakGradientOn U (fun x ↦ V x * w.toFun x)
      (fun x ↦ w.toFun x • v.toH1Function.grad x + V x • w.grad x) := by
    refine HasWeakGradientOn.of_tendsto_eLpNorm_two (u_n := fun n ↦ (F n).toFun)
      (Du_n := fun n ↦ (F n).grad) hf2 hg2 (fun n ↦ (F n).memL2) (fun n ↦ (F n).gradMemL2)
      (fun n ↦ (F n).hasWeakGradient) ?_ fun i ↦ ?_
    · exact hfun.congr fun n ↦ eLpNorm_sub_swap _ _
    · exact (hgrad i).congr fun n ↦ eLpNorm_sub_swap _ _
  let f : H1Function U :=
    { toFun := fun x ↦ V x * w.toFun x
      grad := fun x ↦ w.toFun x • v.toH1Function.grad x + V x • w.grad x
      memL2 := hf2
      gradMemL2 := hg2
      hasWeakGradient := hweak }
  obtain ⟨z, hz⟩ := ljsq_h10_of_memH10 hU f
    (memH10_of_tendsto_H1 hU f F hFmem hfun hgrad)
  exact ⟨z, by rw [hz], by rw [hz]⟩

end LagrangianIntermittency.Sobolev
