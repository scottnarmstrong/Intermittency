module

public import AZCondensed.Fresh.AppShell.Integrated
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial differentiation of the scale-integrated shell identity. -/

public section

open MeasureTheory Homogenization Filter Set
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

private theorem hasFDerivAt_shell_weighted_integral {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {K : Set Y} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {V : Y → ℝ} (hV : Integrable V μ) (x : X)
    {F : X → Y → ℝ} {D : X → Y → X →L[ℝ] ℝ}
    (hF₀ : ContinuousOn (F x) K)
    (hD₀ : ContinuousOn (fun p : X × Y ↦ D p.1 p.2) (Metric.closedBall x 1 ×ˢ K))
    (hFm : ∀ t, AEStronglyMeasurable (F t) μ)
    (hDm : AEStronglyMeasurable (D x) μ)
    (hd : ∀ t y, y ∈ K → HasFDerivAt (fun v ↦ F v y) (D t y) t) :
    HasFDerivAt (fun t ↦ ∫ y, V y * F t y ∂μ) (∫ y, V y • D x y ∂μ) x := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF₀
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn hD₀
  have hi : Integrable (fun y ↦ V y * F x y) μ := by
    refine (hV.norm.const_mul B).mono' (hV.aestronglyMeasurable.mul (hFm x)) ?_
    filter_upwards [hμ] with y hy
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
    (F := fun t y ↦ V y * F t y) (F' := fun t y ↦ V y • D t y)
    (bound := fun y ↦ C * ‖V y‖) (Metric.ball_mem_nhds x zero_lt_one)
    (.of_forall fun t ↦ hV.aestronglyMeasurable.mul (hFm t))
    hi (hV.aestronglyMeasurable.smul hDm) ?_ (hV.norm.const_mul C) ?_)
  · filter_upwards [hμ] with y hy t ht
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (t, y) ⟨Metric.ball_subset_closedBall ht, hy⟩) (norm_nonneg _)
  · filter_upwards [hμ] with y hy t _
    exact (hd t y hy).const_mul (V y)

variable {d : ℕ}

theorem shell_dilated_kernel_fderiv (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContDiff ℝ ∞ g) (r : ℝ) (x y : Vec d) :
    HasFDerivAt (fun t ↦ mollifierDilate g r (toEuc (t - y)))
      ((r ^ (-(d : ℤ)) * r⁻¹) • (fderiv ℝ g (r⁻¹ • toEuc (x - y))).comp
        (toEuc (d := d)).toContinuousLinearMap) x := by
  have h := ((hg.differentiable (by simp) _).hasFDerivAt.comp x
    ((toEuc.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_smul r⁻¹)).const_mul
      (r ^ (-(d : ℤ)))
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, map_smul, Function.comp_apply, Pi.smul_apply, id_eq, sub_eq_neg_add]
  ring

theorem shell_column_kernel_deriv (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : Vec d) {Q : Set (Vec d)}
    (hQ : Bornology.IsBounded Q) (hQo : IsOpen Q)
    {V : Vec d → ℝ} (hV : IntegrableOn V Q) :
    HasFDerivAt (fun t ↦ ∫ y in Q, V y * mollifierDilate g r (toEuc (t - y)))
      (∫ y in Q, V y • fderiv ℝ (fun t ↦ mollifierDilate g r (toEuc (t - y))) x) x := by
  let D (t y : Vec d) := fderiv ℝ (fun s ↦ mollifierDilate g r (toEuc (s - y))) t
  have he (t y : Vec d) :
      D t y = (r ^ (-(d : ℤ)) * r⁻¹) • (fderiv ℝ g (r⁻¹ • toEuc (t - y))).comp
        (toEuc (d := d)).toContinuousLinearMap :=
    (shell_dilated_kernel_fderiv g hg r t y).fderiv
  have hc : Continuous (fun p : Vec d × Vec d ↦ toEuc (p.1 - p.2)) :=
    toEuc.continuous.comp (continuous_fst.sub continuous_snd)
  have hsc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • v) := continuous_const_smul _
  have hcF : Continuous (fun p : Vec d × Vec d ↦ mollifierDilate g r (toEuc (p.1 - p.2))) :=
    continuous_const.mul (hg.continuous.comp (hsc.comp hc))
  have hcD : Continuous (fun p : Vec d × Vec d ↦ D p.1 p.2) := by
    let B := (toEuc (d := d)).toContinuousLinearMap
    have hcL : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L.comp B) :=
      continuous_id.clm_comp (continuous_const (y := B))
    have hcS : Continuous (fun L : Vec d →L[ℝ] ℝ ↦ (r ^ (-(d : ℤ)) * r⁻¹) • L) :=
      continuous_const_smul _
    simp_rw [he]
    exact hcS.comp (hcL.comp ((hg.continuous_fderiv (by simp)).comp (hsc.comp hc)))
  refine hasFDerivAt_shell_weighted_integral hQ.isCompact_closure
    ((ae_restrict_mem hQo.measurableSet).mono fun _ h ↦ subset_closure h) hV x
    (hcF.comp (continuous_const.prodMk continuous_id)).continuousOn hcD.continuousOn
    (fun t ↦ (hcF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
  exact fun t y _ ↦ (shell_dilated_kernel_fderiv g hg r t y).congr_fderiv (he t y).symm

private theorem shell_radius_integral_hasFDerivAt
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (x : Vec d)
    {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q) (hQo : IsOpen Q)
    {V : Vec d → ℝ} (hV : IntegrableOn V Q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    HasFDerivAt (fun t ↦ ∫ r in ε..1, r * ∫ y in Q, V y * mollifierDilate g r (toEuc (t - y)))
      (∫ r in ε..1, r • ∫ y in Q, V y •
        fderiv ℝ (fun t ↦ mollifierDilate g r (toEuc (t - y))) x) x := by
  let I := Icc ε 1
  let K := I ×ˢ closure Q
  let μ : Measure ℝ := volume.restrict (Ioc ε 1)
  let ν : Measure (Vec d) := volume.restrict Q
  let S := Metric.closedBall x 1
  let F (t : Vec d) (p : ℝ × Vec d) := p.1 * mollifierDilate g p.1 (toEuc (t - p.2))
  let D (t : Vec d) (p : ℝ × Vec d) := p.1 •
    fderiv ℝ (fun s : Vec d ↦ mollifierDilate g p.1 (toEuc (s - p.2))) t
  let H (p : ℝ × Vec d) := V p.2
  have hK : IsCompact K := isCompact_Icc.prod hQ.isCompact_closure
  have hKe : ∀ᵐ p ∂μ.prod ν, p ∈ K := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod isClosed_closure.measurableSet)).2
    have ha : ∀ᵐ a ∂μ, a ∈ I := (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ Ioc_subset_Icc_self h
    have hb : ∀ᵐ y ∂ν, y ∈ closure Q :=
      (ae_restrict_mem hQo.measurableSet).mono fun _ h ↦ subset_closure h
    filter_upwards [ha] with r hr
    exact hb.mono fun y hy ↦ ⟨hr, hy⟩
  have hHi : Integrable H (μ.prod ν) := hV.comp_snd μ
  have he (t : Vec d) (p : ℝ × Vec d) :
      D t p = p.1 • ((p.1 ^ (-(d : ℤ)) * p.1⁻¹) •
        (fderiv ℝ g (p.1⁻¹ • toEuc (t - p.2))).comp
          (toEuc (d := d)).toContinuousLinearMap) := by
    unfold D
    rw [(shell_dilated_kernel_fderiv g hg p.1 t p.2).fderiv]
  have hpos : ∀ p : Vec d × (ℝ × Vec d), p ∈ S ×ˢ K → 0 < p.2.1 :=
    fun p hp ↦ hε.trans_le hp.2.1.1
  have hg1 : Continuous (fun p : Vec d × (ℝ × Vec d) ↦ p.2.1) := continuous_snd.fst
  have hinv := (hg1.continuousOn : ContinuousOn _ (S ×ˢ K)).inv₀ (fun p hp ↦ (hpos p hp).ne')
  have hp := hinv.pow d
  have harg : Continuous (fun p : Vec d × (ℝ × Vec d) ↦ toEuc (p.1 - p.2.2)) :=
    toEuc.continuous.comp (continuous_fst.sub continuous_snd.snd)
  have hcF : ContinuousOn (fun p : Vec d × (ℝ × Vec d) ↦ F p.1 p.2) (S ×ˢ K) := by
    simp only [F, mollifierDilate, zpow_neg, zpow_natCast, ← inv_pow]
    exact hg1.continuousOn.mul (hp.mul (hg.continuous.comp_continuousOn (hinv.smul harg.continuousOn)))
  have hcD : ContinuousOn (fun p : Vec d × (ℝ × Vec d) ↦ D p.1 p.2) (S ×ˢ K) := by
    simp only [he, zpow_neg, zpow_natCast, ← inv_pow]
    exact hg1.continuousOn.smul ((hp.mul hinv).smul
      (((hg.continuous_fderiv (by simp)).comp_continuousOn (hinv.smul harg.continuousOn)).clm_comp
        continuousOn_const))
  have hs : x ∈ S := Metric.mem_closedBall_self zero_le_one
  have hFs (t : Vec d) : Measurable (F t) := by
    have harg' : Measurable (fun p : ℝ × Vec d ↦ toEuc (t - p.2)) :=
      toEuc.continuous.measurable.comp (measurable_const.sub measurable_snd)
    simp only [F, mollifierDilate, zpow_neg, zpow_natCast, ← inv_pow]
    exact measurable_fst.mul ((measurable_fst.inv.pow_const _).mul
      (hg.continuous.measurable.comp (measurable_fst.inv.smul harg')))
  have hDs (t : Vec d) : Measurable (D t) := by
    have harg' : Measurable (fun p : ℝ × Vec d ↦ toEuc (t - p.2)) :=
      toEuc.continuous.measurable.comp (measurable_const.sub measurable_snd)
    change Measurable (fun p ↦ D t p)
    simp only [he, zpow_neg, zpow_natCast, ← inv_pow]
    let B := (toEuc (d := d)).toContinuousLinearMap
    have hcL : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L.comp B) :=
      continuous_id.clm_comp (continuous_const (y := B))
    exact measurable_fst.smul ((measurable_fst.inv.pow_const _ |>.mul measurable_fst.inv).smul
      (hcL.measurable.comp ((hg.continuous_fderiv (by simp)).measurable.comp (measurable_fst.inv.smul harg'))))
  have hdiff : HasFDerivAt (fun t ↦ ∫ p, H p * F t p ∂μ.prod ν)
      (∫ p, H p • D x p ∂μ.prod ν) x := by
    refine hasFDerivAt_shell_weighted_integral hK hKe hHi x
      (hcF.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hp ↦ ⟨hs, hp⟩))
      hcD (fun t ↦ (hFs t).aestronglyMeasurable) (hDs x).aestronglyMeasurable ?_
    intro t p _
    exact ((shell_dilated_kernel_fderiv g hg p.1 t p.2).congr_fderiv
      (shell_dilated_kernel_fderiv g hg p.1 t p.2).fderiv.symm).const_mul p.1
  have hprod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {A : ℝ × Vec d → E} (hA : AEStronglyMeasurable A (μ.prod ν)) (hcA : ContinuousOn A K) :
      Integrable (fun p ↦ H p • A p) (μ.prod ν) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcA
    refine (hHi.norm.const_mul B).mono' (hHi.aestronglyMeasurable.smul hA) ?_
    filter_upwards [hKe] with p hp
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB p hp) (norm_nonneg _)
  have hFe : (fun t ↦ ∫ p, H p * F t p ∂μ.prod ν) =ᶠ[𝓝 x]
      fun t ↦ ∫ r in ε..1, r * ∫ y in Q, V y * mollifierDilate g r (toEuc (t - y)) := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with t ht
    have hi : Integrable (fun p ↦ H p * F t p) (μ.prod ν) :=
      hprod (A := F t) (hFs t).aestronglyMeasurable
        (hcF.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hp ↦ ⟨ht, hp⟩))
    rw [intervalIntegral.integral_of_le hε1, integral_prod (fun p ↦ H p * F t p) hi]
    apply integral_congr_ae
    exact .of_forall fun r ↦ by
      change (∫ y in Q, V y * (r * mollifierDilate g r (toEuc (t - y)))) = _
      simp_rw [mul_left_comm (V _), integral_const_mul]
  have hDe : (∫ p, H p • D x p ∂μ.prod ν) =
      ∫ r in ε..1, r • ∫ y in Q, V y •
        fderiv ℝ (fun t ↦ mollifierDilate g r (toEuc (t - y))) x := by
    rw [intervalIntegral.integral_of_le hε1, integral_prod _ (hprod (hDs x).aestronglyMeasurable
      (hcD.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hp ↦ ⟨hs, hp⟩)))]
    apply integral_congr_ae
    exact .of_forall fun r ↦ by
      simp only [D, H, smul_comm (V _)]
      exact integral_smul r _
  rw [← hDe]
  exact hdiff.congr_of_eventuallyEq hFe.symm

variable [NeZero d]

/-- Lemma 4.2 (integrated convolution). The order-zero and first spatial derivative identities
between scales ε and 1. -/
theorem one_shell_tensor_mollification_and_derivative_eq_integral (z : Vec d) (m : ℤ)
    (j : ShellField d) (e : Vec d) (i : Fin d) (x : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let Q := cube z m
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ matVecMul (oneShellTensor z m j y) e i
    let F := fun y ↦ ∑ k : Fin d, euclideanCoordSecondDeriv k i
      (fun t ↦ matVecMul (j t) e k) y
    (∫ y in Q, V y * mollifierDilate φ ε (toEuc (x - y))) =
      (∫ y in Q, V y * mollifierDilate φ 1 (toEuc (x - y))) +
        (∫ r in ε..1, r * ∫ y in Q, F y * mollifierDilate ψ r (toEuc (x - y))) ∧
    (∫ y in Q, V y • fderiv ℝ (fun t ↦ mollifierDilate φ ε (toEuc (t - y))) x) =
      (∫ y in Q, V y • fderiv ℝ (fun t ↦ mollifierDilate φ 1 (toEuc (t - y))) x) +
        (∫ r in ε..1, r • ∫ y in Q, F y •
          fderiv ℝ (fun t ↦ mollifierDilate ψ r (toEuc (t - y))) x) := by
  intro Q φ ψ V F
  have hb := (Model.cube_isDomain z m).2.1
  have ho := (Model.cube_isDomain z m).1
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hVi : IntegrableOn V Q := by
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    exact ((p.comp_memLp' (Lp.memLp (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (oneShellSolution z m j e))))).ae_eq
        ((oneShellTensor_mulVec_ae z m j e).mono fun y hy ↦ congrFun hy.symm i)).integrable one_le_two
  have hFi : IntegrableOn F Q := (continuous_shell_grad_div_column j e i).continuousOn.integrableOn_compact
    hb.isCompact_closure |>.mono_set subset_closure
  have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hsφ : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hψ := shell_primitive_contDiff φ hφ
    (radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hsφ
      (fun _ _ h ↦ radialKernelScaled_radial d h)
      (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
  let C (r : ℝ) (t : Vec d) := ∫ y in Q, V y * mollifierDilate φ r (toEuc (t - y))
  let I (t : Vec d) := ∫ r in ε..1, r * ∫ y in Q, F y * mollifierDilate ψ r (toEuc (t - y))
  have hloc : ∀ t ∈ euclideanBall x (1 / 32), C ε t = C 1 t + I t := by
    intro t ht
    apply one_shell_tensor_mollification_eq_integral z m j e i t hε hε1.le
    intro y hy
    apply hx
    apply (mem_euclideanBall_toEuc_iff y x (by norm_num)).1
    have hyt : dist (toEuc y) (toEuc t) ≤ 1 / 16 := by
      change euclideanSqDist y t ≤ (1 * (1 / 16 : ℝ)) ^ 2 at hy
      rw [dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      rw [norm_sq_toEuc_sub]
      simpa only [one_mul] using hy
    have htx := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff t x (by norm_num)).2 ht)
    exact Metric.mem_ball.2 ((dist_triangle _ (toEuc t) _).trans_lt (by linarith))
  have hEq : C ε =ᶠ[𝓝 x] fun t ↦ C 1 t + I t := by
    filter_upwards [(isOpen_euclideanBall x (1 / 32)).mem_nhds
      (center_mem_euclideanBall x (by norm_num))] with t ht
    exact hloc t ht
  refine ⟨hloc x (center_mem_euclideanBall x (by norm_num)), ?_⟩
  have hleft := shell_column_kernel_deriv φ hφ ε x hb ho hVi
  have hright := (shell_column_kernel_deriv φ hφ 1 x hb ho hVi).add
    (shell_radius_integral_hasFDerivAt ψ hψ x hb ho hFi hε hε1.le)
  exact hleft.fderiv.symm.trans (hEq.fderiv_eq.trans hright.fderiv)

end AZCondensed
