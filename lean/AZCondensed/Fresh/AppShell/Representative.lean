module

public import AZCondensed.Fresh.AppShell.Integrated
import AZCondensed.Fresh.AppShell.Mollification
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The continuous interior representative of the one-shell tensor. -/

public section

open MeasureTheory Homogenization Filter Set
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem shell_mul_basis (A : Mat d) (i k : Fin d) :
    matVecMul A (Pi.single k 1) i = A i k := by
  change (A.mulVec (Pi.single k 1)) i = _
  rw [Matrix.mulVec_single_one]
  rfl

omit [NeZero d] in
private theorem continuous_shell_correction
    (F : Vec d → ℝ) (hc : Continuous F) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16)) :
    Continuous (fun p : Vec d × ℝ ↦ p.2 * ∫ v : Vec d, F (p.1 - p.2 • v) * ψ (toEuc v)) := by
  let D (x : Vec d) (r : ℝ) := r * ∫ v : Vec d, F (x - r • v) * ψ (toEuc v)
  let K := Metric.closedBall (0 : Vec d) 1
  have hzero (v : Vec d) (hv : v ∉ K) : ψ (toEuc v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := Metric.mem_closedBall.1 (hψs ht)
    rw [dist_zero_right] at hh
    exact hv (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((norm_le_norm_toEuc v).trans hh).trans (by norm_num))
  have hC : Continuous (fun p : (Vec d × ℝ) × Vec d ↦
      F (p.1.1 - p.1.2 • p.2) * ψ (toEuc p.2)) :=
    (hc.comp (continuous_fst.fst.sub (continuous_fst.snd.smul continuous_snd))).mul
      (hψ.comp (toEuc.continuous.comp continuous_snd))
  have hC' := continuous_parametric_integral_of_continuous
    (f := fun (p : Vec d × ℝ) (v : Vec d) ↦ F (p.1 - p.2 • v) * ψ (toEuc v)) hC
    (μ := (volume : Measure (Vec d))) (s := K) (isCompact_closedBall _ _)
  have hEq : (fun p : Vec d × ℝ ↦ D p.1 p.2) =
      fun p : Vec d × ℝ ↦ p.2 * ∫ v in K, F (p.1 - p.2 • v) * ψ (toEuc v) := by
    funext p
    change p.2 * (∫ v, F (p.1 - p.2 • v) * ψ (toEuc v)) =
      p.2 * ∫ v in K, F (p.1 - p.2 • v) * ψ (toEuc v)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun v hv ↦ by
      rw [hzero v hv, mul_zero])]
  rw [hEq]
  exact continuous_snd.mul hC'

omit [NeZero d] in
private theorem continuous_shell_smoothing {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q)
    {V : Vec d → ℝ} (hV : IntegrableOn V Q)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (b : ℝ) :
    Continuous (fun x ↦ ∫ y in Q, V y * mollifierDilate φ b (toEuc (x - y))) := by
  have hQae : ∀ᵐ y ∂volume.restrict Q, y ∈ closure Q :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  have harg : Continuous (fun p : Vec d × Vec d ↦ toEuc (p.1 - p.2)) :=
    toEuc.continuous.comp (continuous_fst.sub continuous_snd)
  have hsc₀ : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ b⁻¹ • u) := continuous_const_smul _
  have hsc : Continuous (fun p : Vec d × Vec d ↦ b⁻¹ • toEuc (p.1 - p.2)) := hsc₀.comp harg
  have hK : Continuous (fun p : Vec d × Vec d ↦ mollifierDilate φ b (toEuc (p.1 - p.2))) :=
    continuous_const.mul (hφ.comp hsc)
  apply continuous_iff_continuousAt.2
  intro x
  have hmeas (a : Vec d) : AEStronglyMeasurable
      (fun y ↦ mollifierDilate φ b (toEuc (a - y))) (volume.restrict Q) :=
    (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h := continuousOn_shell_weighted_integral
    (F := fun a y ↦ mollifierDilate φ b (toEuc (a - y)))
    (isCompact_closedBall x 1) hQ.isCompact_closure hQae hV hK.continuousOn (fun a _ ↦ hmeas a)
  exact (h x (Metric.mem_closedBall_self zero_le_one)).continuousAt
    (Metric.closedBall_mem_nhds x zero_lt_one)

private theorem shell_column_kernel_rep (z : Vec d) (m : ℤ)
    (j : ShellField d) (i k : Fin d) {b : ℝ} (hb : 0 < b) :
    let Q := cube z m
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ oneShellTensor z m j y i k
    let F := fun y ↦ ∑ l : Fin d, euclideanCoordSecondDeriv l i
      (fun t ↦ matVecMul (j t) (Pi.single k 1) l) y
    let G := fun x ↦ (∫ y in Q, V y * mollifierDilate φ b (toEuc (x - y))) +
      ∫ r in 0..b, r * ∫ v : Vec d, F (x - r • v) * ψ (toEuc v)
    Continuous G ∧ ∀ᵐ x ∂volume.restrict Q,
      euclideanClosedBall x (b * (1 / 16)) ⊆ Q → G x = V x := by
  intro Q φ ψ V F G
  let W := (Model.cube_isDomain z m).2.1
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 W.measure_lt_top.ne
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hV : IntegrableOn V Q :=
    (L.comp_memLp' (Lp.memLp (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1)))))).integrable one_le_two
  have hQm : MeasurableSet Q := (Model.cube_isDomain z m).1.measurableSet
  have hc : Continuous F := continuous_shell_grad_div_column j (Pi.single k 1) i
  have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hψs : tsupport ψ ⊆ Metric.closedBall 0 (1 / 16) := shell_primitive_support (by norm_num) φ
    (fun v hv ↦ radialKernelScaled_eq_zero_of_le_norm d (by norm_num) hv)
  have hsφ : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hder := (radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hsφ
    (fun _ _ h ↦ radialKernelScaled_radial d h)
    (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
  have hψ : Continuous ψ := (shell_primitive_contDiff φ hφ hder).continuous
  let D (x : Vec d) (r : ℝ) := r * ∫ v : Vec d, F (x - r • v) * ψ (toEuc v)
  have hD : Continuous (fun p : Vec d × ℝ ↦ D p.1 p.2) := continuous_shell_correction F hc ψ hψ hψs
  have hG₁ := continuous_shell_smoothing W hV hφ.continuous b
  have hG₂ : Continuous (fun x ↦ ∫ r in 0..b, D x r) := by
    simp_rw [intervalIntegral.integral_of_le hb.le, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (f := D) hD (μ := volume) isCompact_Icc
  refine ⟨hG₁.add hG₂, ?_⟩
  have hExt : LocallyIntegrable (Q.indicator V) volume :=
    ((integrable_indicator_iff hQm).2 hV).locallyIntegrable
  filter_upwards [ae_restrict_of_ae (ae_tendsto_shell_mollification hExt), ae_restrict_mem hQm]
    with x hlimit hx hball
  let C (r : ℝ) := ∫ y in Q, V y * mollifierDilate φ r (toEuc (x - y))
  have hC : Tendsto C (𝓝[>] 0) (𝓝 (V x)) := by
    rw [Set.indicator_of_mem hx] at hlimit
    refine hlimit.congr (fun r ↦ ?_)
    change (∫ y, Q.indicator V y * mollifierDilate φ r (toEuc (x - y))) = C r
    simp_rw [← Set.indicator_mul_left Q V (fun y ↦ mollifierDilate φ r (toEuc (x - y)))]
    exact integral_indicator hQm
  have hDx : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  have hR : Tendsto (fun r ↦ ∫ s in r..b, D x s) (𝓝[>] 0) (𝓝 (∫ s in 0..b, D x s)) := by
    have hh : Continuous (fun r : ℝ ↦ -(∫ s in b..r, D x s)) :=
      (intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ))
        (fun a b ↦ hDx.intervalIntegrable a b) b).neg
    have hcR : Continuous (fun r : ℝ ↦ ∫ s in r..b, D x s) := by
      simp_rw [intervalIntegral.integral_symm b]
      exact hh
    exact (hcR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hCR : Tendsto C (𝓝[>] 0) (𝓝 (G x)) := by
    refine (tendsto_const_nhds.add hR).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hb] with ε hε
    have h := one_shell_tensor_mollification_eq_integral z m j (Pi.single k 1) i x hε.1 hε.2 hball
    have h' : C ε = C b + (∫ r in ε..b, r * ∫ y in Q, F y * mollifierDilate ψ r (toEuc (x - y))) := by
      simpa only [C, V, F, Q, φ, ψ, shell_mul_basis] using h
    change C b + (∫ r in ε..b, D x r) = C ε
    rw [h']
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hε.2] at hr
    have hr0 := hε.1.trans_le hr.1
    have hS : tsupport (fun y : Vec d ↦ mollifierDilate ψ r (toEuc (x - y))) ⊆ Q := by
      apply (shell_dilated_test_support hr0 hψs x).trans
      intro y hy
      exact hball (hy.trans
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr.2 (by norm_num)) 2))
    change r * (∫ v : Vec d, F (x - r • v) * ψ (toEuc v)) =
      r * ∫ y in Q, F y * mollifierDilate ψ r (toEuc (x - y))
    apply congrArg (r * ·)
    have hZ := setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (μ := (volume : Measure (Vec d)))
      (f := fun y ↦ F y * mollifierDilate ψ r (toEuc (x - y))) (fun y hy ↦ by
        have hzero := image_eq_zero_of_notMem_tsupport (f := fun y ↦ mollifierDilate ψ r (toEuc (x - y)))
          (x := y) (fun ht ↦ hy (hS ht))
        rw [show mollifierDilate ψ r (toEuc (x - y)) = 0 from hzero, mul_zero])
    exact (hZ.trans (integral_shell_dilated_kernel ψ F x hr0)).symm
  exact tendsto_nhds_unique hCR hC

/-- At every point of the open cube the canonical mollifier limit is a
continuous representative of the spatial weak shell tensor. -/
theorem one_shell_tensor_at_continuous_ae_eq (z : Vec d) (m : ℤ) (j : ShellField d) :
    Continuous (oneShellTensorAt z m j) ∧
    ∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x := by
  let Q := cube z m
  have hQ := (Model.cube_isDomain z m).1
  have hcol (i k : Fin d) := exists_continuousOn_representative_of_local hQ
    (fun y ↦ oneShellTensor z m j y i k) (fun x hx ↦ by
      obtain ⟨ρ, hρ, hρQ⟩ := Metric.isOpen_iff.1 hQ x hx
      let S := euclideanBall x (ρ / 2)
      have hSQ : S ⊆ Q := fun y hy ↦ hρQ ((euclideanBall_subset_metricBall (half_pos hρ) hy).trans_le
        (half_le_self hρ.le))
      let b := ρ
      obtain ⟨hG, hGe⟩ := shell_column_kernel_rep z m j i k (b := b) hρ
      refine ⟨ρ / 2, half_pos hρ, hSQ, _, hG.continuousOn, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSQ hGe,
        ae_restrict_mem (isOpen_euclideanBall _ _).measurableSet] with y hy hyS
      apply hy
      intro w hw
      apply hρQ
      have hw' := Metric.mem_closedBall.1 (euclideanClosedBall_subset_metricClosedBall (by positivity) hw)
      have hy' := Metric.mem_ball.1 (euclideanBall_subset_metricBall (half_pos hρ) hyS)
      exact Metric.mem_ball.2 ((dist_triangle w y x).trans_lt (by dsimp [b] at *; linarith)))
  have he (i k : Fin d) :
      ContinuousOn (shrinkingAverageLimit (fun y ↦ oneShellTensor z m j y i k)) Q ∧
        shrinkingAverageLimit (fun y ↦ oneShellTensor z m j y i k) =ᵐ[volume.restrict Q]
          fun y ↦ oneShellTensor z m j y i k := by
    obtain ⟨g, hg, hge⟩ := hcol i k
    have hEq : EqOn (shrinkingAverageLimit (fun y ↦ oneShellTensor z m j y i k)) g Q := by
      intro x hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hQ x hx
      have hs : euclideanBall x r ⊆ Q := (euclideanBall_subset_metricBall hr).trans hsub
      exact shrinkingAverageLimit_eq_of_local hr (hg.mono hs) (ae_restrict_of_ae_restrict_of_subset hs hge)
    refine ⟨hg.congr hEq, ?_⟩
    filter_upwards [hge, ae_restrict_mem hQ.measurableSet] with y hy hyQ
    exact (hEq hyQ).trans hy
  refine ⟨continuous_pi fun i ↦ continuous_pi fun k ↦ ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.1 (he i k).1
  · filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ (he i k).2] with x hx hxQ
    exact Matrix.ext fun i k ↦ hx i k

/-- The order-zero representation of each entry on the interior ball. -/
theorem one_shell_tensor_at_eq_mollification (z : Vec d) (m : ℤ)
    (j : ShellField d) (x : cube z m) (i k : Fin d)
    {b : ℝ} (hb : 0 < b) (hx : euclideanBall x.1 (b * (3 / 32)) ⊆ cube z m) :
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ oneShellTensor z m j y i k
    let F := fun y ↦ ∑ l : Fin d, euclideanCoordSecondDeriv l i
      (fun t ↦ matVecMul (j t) (Pi.single k 1) l) y
    oneShellTensorAt z m j x i k =
      (∫ y in cube z m, V y * mollifierDilate φ b (toEuc (x.1 - y))) +
        ∫ r in 0..b, r * ∫ v : Vec d, F (x.1 - r • v) * ψ (toEuc v) := by
  intro φ ψ V F
  let Q := cube z m
  let B := euclideanBall x.1 (b / 32)
  have hBQ : B ⊆ Q := (euclideanBall_subset_euclideanBall (by positivity) (by linarith)).trans hx
  obtain ⟨hc, hae⟩ := shell_column_kernel_rep z m j i k hb
  have hG := ae_restrict_of_ae_restrict_of_subset hBQ hae
  have he : ∀ᵐ y ∂volume.restrict B,
      (∫ t in Q, V t * mollifierDilate φ b (toEuc (y - t))) +
        (∫ r in 0..b, r * ∫ v : Vec d, F (y - r • v) * ψ (toEuc v)) = V y := by
    filter_upwards [hG, ae_restrict_mem (isOpen_euclideanBall _ _).measurableSet] with y hy hyB
    apply hy
    intro w hw
    apply hx
    apply (mem_euclideanBall_toEuc_iff w x.1 (by positivity)).1
    have hwy : dist (toEuc w) (toEuc y) ≤ b * (1 / 16) := by
      change euclideanSqDist w y ≤ (b * (1 / 16 : ℝ)) ^ 2 at hw
      rw [dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [norm_sq_toEuc_sub]
      exact hw
    have hyx := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff y x.1 (by positivity)).2 hyB)
    exact Metric.mem_ball.2 ((dist_triangle _ (toEuc y) _).trans_lt (by linarith))
  have hs := shrinkingAverageLimit_eq_of_local (x := x.1) (r := b / 32)
    (by positivity) hc.continuousOn he
  exact hs

end AZCondensed
