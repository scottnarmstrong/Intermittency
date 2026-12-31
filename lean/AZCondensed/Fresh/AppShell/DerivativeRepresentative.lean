module

public import AZCondensed.Fresh.AppShell.Representative
public import AZCondensed.Fresh.AppShell.IntegratedDeriv
import AZCondensed.Fresh.AppShell.Mollification
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiability of the interior-representation formula down to scale zero. -/

public section

open MeasureTheory Homogenization Filter Set
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem integral_shell_scaled_kernel_vec {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : EuclideanSpace ℝ (Fin d) → E) (F : Vec d → ℝ) (x : Vec d)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, F y • (r ^ (-(d : ℤ)) • K (r⁻¹ • toEuc (x - y)))) =
      ∫ v, F (x - r • v) • K (toEuc v) := by
  let G (y : Vec d) := F y • (r ^ (-(d : ℤ)) • K (r⁻¹ • toEuc (x - y)))
  have hs : (∫ y, G y) = ∫ y, G (x - y) := by
    have h := (integral_sub_right_eq_self (fun y ↦ G (-y)) x).trans (integral_neg_eq_self G volume)
    simpa only [neg_sub] using h.symm
  let H (v : Vec d) := F (x - r • v) • K (toEuc v)
  have he (v : Vec d) : G (x - v) = r ^ (-(d : ℤ)) • H (r⁻¹ • v) := by
    simp only [G, H, sub_sub_cancel, smul_inv_smul₀ hr.ne', map_smul]
    exact smul_comm _ _ _
  calc
    _ = ∫ v, G (x - v) := hs
    _ = _ := by
      simp only [he]
      rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume H hr.le,
        Module.finrank_fin_fun, smul_smul, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

theorem continuous_shell_shifted_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {F : Vec d → ℝ} (hF : Continuous F)
    {K : EuclideanSpace ℝ (Fin d) → E} (hK : Continuous K)
    (hs : tsupport K ⊆ Metric.closedBall 0 (1 / 16)) :
    Continuous (fun p : Vec d × ℝ ↦ ∫ v : Vec d, F (p.1 - p.2 • v) • K (toEuc v)) := by
  let B := Metric.closedBall (0 : Vec d) 1
  have hz (v : Vec d) (hv : v ∉ B) : K (toEuc v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := Metric.mem_closedBall.1 (hs ht)
    rw [dist_zero_right] at hh
    exact hv (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((norm_le_norm_toEuc v).trans hh).trans (by norm_num))
  let G (p : Vec d × ℝ) (v : Vec d) := F (p.1 - p.2 • v) • K (toEuc v)
  have hG : Continuous (Function.uncurry G) :=
    (hF.comp (continuous_fst.fst.sub (continuous_fst.snd.smul continuous_snd))).smul
      (hK.comp (toEuc.continuous.comp continuous_snd))
  have he : (fun p : Vec d × ℝ ↦ ∫ v : Vec d, G p v) = fun p ↦ ∫ v in B, G p v := by
    funext p
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    change F (p.1 - p.2 • v) • K (toEuc v) = 0
    rw [hz v hv, smul_zero]
  change Continuous (fun p ↦ ∫ v, G p v)
  rw [he]
  exact continuous_parametric_integral_of_continuous hG (isCompact_closedBall _ _)

private theorem shell_radius_correction_hasFDerivAt
    {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q) (hQo : IsOpen Q)
    {F : Vec d → ℝ} (hF : Continuous F)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16))
    (x : Vec d) (hx : euclideanBall x (1 / 8) ⊆ Q) :
    let E := (toEuc (d := d)).toContinuousLinearMap
    let J (v : EuclideanSpace ℝ (Fin d)) := (fderiv ℝ ψ v).comp E
    let S (t : Vec d) (r : ℝ) := r * ∫ v : Vec d, F (t - r • v) * ψ (toEuc v)
    let D (t : Vec d) (r : ℝ) := ∫ v : Vec d, F (t - r • v) • J (toEuc v)
    HasFDerivAt (fun t ↦ ∫ r in 0..1, S t r) (∫ r in 0..1, D x r) x ∧
      Continuous (fun t ↦ ∫ r in 0..1, D t r) := by
  intro E J S D
  have hJs : tsupport J ⊆ Metric.closedBall 0 (1 / 16) := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall)
    intro u hu
    apply hψs
    by_contra hn
    exact hu (by simp [J, fderiv_of_notMem_tsupport ℝ hn])
  have hJ : Continuous J := (hψ.continuous_fderiv (by simp)).clm_comp continuous_const
  have hD : Continuous (fun p : Vec d × ℝ ↦ D p.1 p.2) := continuous_shell_shifted_integral hF hJ hJs
  have hS : Continuous (fun p : Vec d × ℝ ↦ S p.1 p.2) := by
    apply continuous_snd.mul
    exact continuous_shell_shifted_integral hF hψ.continuous hψs
  refine ⟨?_, ?_⟩
  · let U := euclideanBall x (1 / 32)
    have hU := (isOpen_euclideanBall x (1 / 32)).mem_nhds (center_mem_euclideanBall x (by norm_num))
    let C := Metric.closedBall x (1 / 32)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x (1 / 32 : ℝ)).prod isCompact_Icc).exists_bound_of_continuousOn
      (s := C ×ˢ Icc (0 : ℝ) 1) hD.continuousOn
    have hFi : IntegrableOn F Q := (hF.continuousOn.integrableOn_compact hQ.isCompact_closure).mono_set subset_closure
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure ℝ)) (bound := fun _ ↦ B) (s := U) hU
      (.of_forall fun t ↦ (hS.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hS.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
      (continuous_const.intervalIntegrable _ _) ?_
    · exact .of_forall fun r hr t ht ↦ hB (t, r)
        ⟨Metric.ball_subset_closedBall (euclideanBall_subset_metricBall (by norm_num) ht),
          Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hr)⟩
    · refine .of_forall fun r hr t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at hr
      have hb (a : Vec d) (ha : a ∈ U) : euclideanClosedBall a (r * (1 / 16)) ⊆ Q := by
        intro y hy
        apply hx
        apply (mem_euclideanBall_toEuc_iff y x (show (0 : ℝ) < 1 / 8 by norm_num)).1
        have hyt : dist (toEuc y) (toEuc a) ≤ r * (1 / 16) := by
          rw [dist_eq_norm]
          apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.1.le (by norm_num))).1
          rw [norm_sq_toEuc_sub]
          exact hy
        have htx := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff a x (by norm_num)).2 ha)
        exact Metric.mem_ball.2 ((dist_triangle (toEuc y) (toEuc a) (toEuc x)).trans_lt
          (by linarith only [hyt, htx, hr.2]))
      let P (v : Vec d) := mollifierDilate ψ r (toEuc v)
      let L (v : Vec d) := r ^ (-(d : ℤ)) • J (r⁻¹ • toEuc v)
      have hL (y : Vec d) (hy : y ∉ Q) : L (t - y) = 0 := by
        have hnot : r⁻¹ • toEuc (t - y) ∉ tsupport J := by
          intro h
          apply hy
          apply hb t ht
          change euclideanSqDist y t ≤ (r * (1 / 16 : ℝ)) ^ 2
          have hh := Metric.mem_closedBall.1 (hJs h)
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.1.le),
            ← div_eq_inv_mul, div_le_iff₀ hr.1, mul_comm] at hh
          rw [← norm_sq_toEuc_sub, norm_sub_rev]
          rw [map_sub] at hh
          exact pow_le_pow_left₀ (norm_nonneg _) hh 2
        change r ^ (-(d : ℤ)) • J (r⁻¹ • toEuc (t - y)) = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
      have hcf := (shell_column_kernel_deriv ψ hψ r t hQ hQo hFi).const_mul r
      have hd : (r • ∫ y in Q, F y • fderiv ℝ (fun u ↦ P (u - y)) t) = D t r := by
        simp_rw [← integral_smul, smul_comm r (F _)]
        have he (y : Vec d) : r • fderiv ℝ (fun u ↦ P (u - y)) t = L (t - y) := by
          rw [show fderiv ℝ (fun u ↦ P (u - y)) t = _ from (shell_dilated_kernel_fderiv ψ hψ r t y).fderiv,
            smul_smul]
          simp only [L, J, E]
          congr 1
          rw [mul_left_comm, mul_inv_cancel₀ hr.1.ne', mul_one]
        simp_rw [he]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
          (fun y hy ↦ by rw [hL y hy, smul_zero])]
        exact integral_shell_scaled_kernel_vec J F t hr.1
      refine (hcf.congr_fderiv hd).congr_of_eventuallyEq ?_
      have hglobal (a : Vec d) (ha : a ∈ U) :
          r * (∫ y in Q, F y * P (a - y)) = S a r := by
        have ha' (y : Vec d) (hy : y ∉ Q) : P (a - y) = 0 := by
          apply image_eq_zero_of_notMem_tsupport (f := fun y : Vec d ↦ P (a - y))
          exact fun h ↦ hy (hb a ha (shell_dilated_test_support hr.1 hψs a h))
        dsimp only [S]
        apply congrArg (r * ·)
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
          (fun y hy ↦ by rw [ha' y hy, mul_zero])]
        exact integral_shell_dilated_kernel ψ F a hr.1
      filter_upwards [(isOpen_euclideanBall x (1 / 32)).mem_nhds ht] with a ha
      exact (hglobal a ha).symm
  · simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (f := D) hD (μ := volume) isCompact_Icc

variable [NeZero d]

/-- Equation (4.16). The weak shell tensor has a continuous interior representative. Its value and
first derivative are the corresponding smoothed weak response plus the scale-integrated forcing. The
integrands use the change of variables y = x - rv. -/
theorem one_shell_tensor_at_representation (z : Vec d) (m : ℤ) (j : ShellField d)
    (x : Vec d) (i k : Fin d) (hx : euclideanBall x (1 / 8) ⊆ cube z m) :
    let Q := cube z m
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ oneShellTensor z m j y i k
    let F := fun y ↦ ∑ l : Fin d, euclideanCoordSecondDeriv l i
      (fun t ↦ matVecMul (j t) (Pi.single k 1) l) y
    let E := (toEuc (d := d)).toContinuousLinearMap
    let G (t : Vec d) := (∫ y in Q, V y * φ (toEuc (t - y))) +
      ∫ r in 0..1, r * ∫ v : Vec d, F (t - r • v) * ψ (toEuc v)
    let D (t : Vec d) := (∫ y in Q, V y • (fderiv ℝ φ (toEuc (t - y))).comp E) +
      ∫ r in 0..1, ∫ v : Vec d, F (t - r • v) • (fderiv ℝ ψ (toEuc v)).comp E
    shrinkingAverageLimit V x = G x ∧
      HasFDerivAt (shrinkingAverageLimit V) (D x) x ∧ Continuous G ∧ Continuous D := by
  intro Q φ ψ V F E G D
  have hQo := (Model.cube_isDomain z m).1
  have hQ := (Model.cube_isDomain z m).2.1
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  have hV : IntegrableOn V Q :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1)))))).integrable one_le_two
  have hF : Continuous F := continuous_shell_grad_div_column j (Pi.single k 1) i
  have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hφs : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hψ := shell_primitive_contDiff φ hφ
    (radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hφs
      (fun _ _ h ↦ radialKernelScaled_radial d h)
      (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
  have hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16) := shell_primitive_support (by norm_num) φ
    (fun v hv ↦ radialKernelScaled_eq_zero_of_le_norm d (by norm_num) hv)
  obtain ⟨hcor, hcorC⟩ := shell_radius_correction_hasFDerivAt hQ hQo hF hψ hψs x hx
  let A (t y : Vec d) := φ (toEuc (t - y))
  let L (t y : Vec d) := (fderiv ℝ φ (toEuc (t - y))).comp E
  have ha : Continuous (Function.uncurry A) :=
    hφ.continuous.comp (toEuc.continuous.comp (continuous_fst.sub continuous_snd))
  have hl : Continuous (Function.uncurry L) :=
    ((hφ.continuous_fderiv (by simp)).comp (toEuc.continuous.comp
      (continuous_fst.sub continuous_snd))).clm_comp continuous_const
  have hweighted {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
      [SecondCountableTopology T] {C : Vec d → Vec d → T} (hc : Continuous (Function.uncurry C)) :
      Continuous (fun t ↦ ∫ y in Q, V y • C t y) := by
    apply continuous_iff_continuousAt.2
    intro t
    have H := continuousOn_shell_weighted_integral (isCompact_closedBall t 1) hQ.isCompact_closure
      ((ae_restrict_mem hQo.measurableSet).mono fun _ hv ↦ subset_closure hv) hV hc.continuousOn
      (fun a _ ↦ (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact (H t (Metric.mem_closedBall_self zero_le_one)).continuousAt
      (Metric.closedBall_mem_nhds t zero_lt_one)
  have hS : Continuous (fun p : Vec d × ℝ ↦ p.2 * ∫ v : Vec d, F (p.1 - p.2 • v) * ψ (toEuc v)) :=
    continuous_snd.mul (continuous_shell_shifted_integral hF hψ.continuous hψs)
  have hg : Continuous G := by
    refine (hweighted ha).add ?_
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (f := fun t r ↦
      r * ∫ v : Vec d, F (t - r • v) * ψ (toEuc v)) hS (μ := volume) isCompact_Icc
  have hd : Continuous D := (hweighted hl).add hcorC
  have hGderiv : HasFDerivAt G (D x) x := by
    have hb := shell_column_kernel_deriv φ hφ 1 x hQ hQo hV
    have hL (y : Vec d) : fderiv ℝ (fun t ↦ mollifierDilate φ 1 (toEuc (t - y))) x = L x y := by
      rw [(shell_dilated_kernel_fderiv φ hφ 1 x y).fderiv]
      simp only [one_zpow, inv_one, one_mul, one_smul, L, E]
    simp_rw [hL, mollifierDilate, one_zpow, inv_one, one_smul, one_mul] at hb
    exact hb.add hcor
  have hsmall (t : Vec d) (ht : t ∈ euclideanBall x (1 / 32)) : euclideanBall t (3 / 32) ⊆ Q := by
    intro y hy
    apply hx
    apply (mem_euclideanBall_toEuc_iff y x (by norm_num)).1
    have hyt := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff y t (by norm_num)).2 hy)
    have htx := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff t x (by norm_num)).2 ht)
    exact Metric.mem_ball.2 ((dist_triangle _ (toEuc t) _).trans_lt (by linarith))
  have he (t : Vec d) (ht : t ∈ euclideanBall x (1 / 32)) : shrinkingAverageLimit V t = G t := by
    have htQ := hsmall t ht (center_mem_euclideanBall t (by norm_num))
    have H := one_shell_tensor_at_eq_mollification z m j ⟨t, htQ⟩ i k
      (b := 1) one_pos (by simpa only [one_mul] using hsmall t ht)
    simpa only [oneShellTensorAt, V, G, Q, F, φ, ψ, mollifierDilate, one_zpow, inv_one, one_smul, one_mul] using H
  refine ⟨he x (center_mem_euclideanBall x (by norm_num)), hGderiv.congr_of_eventuallyEq ?_, hg, hd⟩
  filter_upwards [(isOpen_euclideanBall x (1 / 32)).mem_nhds
    (center_mem_euclideanBall x (by norm_num))] with t ht
  exact he t ht

end AZCondensed
