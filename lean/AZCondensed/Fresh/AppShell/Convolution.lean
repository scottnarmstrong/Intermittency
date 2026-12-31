module

public import AZCondensed.Fresh.AppShell.Distribution
public import AZCondensed.Fresh.Real.Mollifier
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderKernel
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderLapTransfer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scale differentiation of the single-shell response convolved with a radial mollifier. -/

public section

open MeasureTheory Homogenization InnerProductSpace Filter
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form
open scoped ENNReal ContDiff Gradient Laplacian Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem shell_primitive_contDiff (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hψ : ∀ x, HasGradientAt (radialMollifierPrimitive φ) (-φ x • x) x) :
    ContDiff ℝ ∞ (radialMollifierPrimitive φ) := by
  apply contDiff_infty_iff_fderiv.2
  refine ⟨fun x ↦ (hψ x).hasFDerivAt.differentiableAt, ?_⟩
  have he : fderiv ℝ (radialMollifierPrimitive φ) =
      fun x ↦ -φ x • innerSL ℝ x := by
    funext x
    rw [(hψ x).hasFDerivAt.fderiv]
    ext v
    simp [toDual_apply_apply]
  rw [he]
  have hc : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ x) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).contDiff
  exact hφ.neg.smul hc

theorem shell_primitive_support {R : ℝ} (hR : 0 < R)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hzero : ∀ w, R ≤ ‖w‖ → φ w = 0) :
    tsupport (radialMollifierPrimitive φ) ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro w hw
  by_contra hn
  have hlt : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  apply hw
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have he : firstCoordVec d = Pi.single i 1 := by
    ext k
    simp only [firstCoordVec, Pi.single_apply, ← Fin.val_inj, i]
  have hn1 : ‖(WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [he, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  rw [radialMollifierPrimitive, setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) ?_,
    integral_zero]
  intro t ht
  change ‖w‖ < t at ht
  have hnorm : R ≤ ‖t • (WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d))‖ := by
    rw [norm_smul, hn1, mul_one, Real.norm_of_nonneg (hR.trans (hlt.trans ht)).le]
    exact (hlt.trans ht).le
  change t * φ (t • WithLp.toLp 2 (firstCoordVec d)) = 0
  rw [hzero _ hnorm, mul_zero]

omit [NeZero d] in
theorem shell_dilated_test_support {R r : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : tsupport ψ ⊆ Metric.closedBall 0 R)
    (x : Vec d) :
    tsupport (fun y : Vec d ↦ mollifierDilate ψ r (toEuc (x - y))) ⊆
      euclideanClosedBall x (r * R) := by
  have he (y : Vec d) : ‖(toEuc (x - y) : EuclideanSpace ℝ (Fin d))‖ =
      euclideanDist y x := by
    rw [← neg_sub, map_neg, norm_neg, map_sub]
    apply (sq_eq_sq₀ (norm_nonneg _) (euclideanNorm_nonneg _)).1
    rw [norm_sq_toEuc_sub, euclideanSqDist_eq_euclideanDist_sq]
    rfl
  apply closure_minimal _ (isClosed_euclideanClosedBall x (r * R))
  intro y hy
  have hm : r⁻¹ • toEuc (x - y) ∈ tsupport ψ := by
    apply subset_tsupport
    intro hz
    exact hy (by change r ^ (-(d : ℤ)) * ψ (r⁻¹ • toEuc (x - y)) = 0; rw [hz, mul_zero])
  have h := hψ hm
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    he] at h
  have hd : euclideanDist y x ≤ r * R := by
    rw [mul_comm, ← div_le_iff₀ hr, div_eq_inv_mul]
    exact h
  change euclideanSqDist y x ≤ (r * R) ^ 2
  rw [euclideanSqDist_eq_euclideanDist_sq]
  exact pow_le_pow_left₀ (euclideanNorm_nonneg _) hd 2

omit [NeZero d] in
private theorem shell_kernel_integral_hasDerivAt {Q : Set (Vec d)}
    (hQ : Bornology.IsBounded Q) {V : Vec d → ℝ} (hV : IntegrableOn V Q)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hderiv : ∀ (r : ℝ), 0 < r → ∀ w, HasDerivAt (fun s ↦ mollifierDilate φ s w)
      (r * Δ (mollifierDilate ψ r) w) r)
    (x : Vec d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ ∫ y in Q, V y * mollifierDilate φ s (toEuc (x - y)))
      (∫ y in Q, V y * (r * Δ (mollifierDilate ψ r) (toEuc (x - y)))) r := by
  let K (s : ℝ) (y : Vec d) := mollifierDilate φ s (toEuc (x - y))
  let D (s : ℝ) (y : Vec d) := s * Δ (mollifierDilate ψ s) (toEuc (x - y))
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hL : Continuous (Δ ψ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ fun i _ ↦
      ContinuousEval.continuous_eval.comp ((hψ₂.continuous_iteratedFDeriv (le_refl _)).prodMk continuous_const)
  have hD (s : ℝ) : ∀ w,
      s * Δ (mollifierDilate ψ s) w = s * (s⁻¹ ^ d * (s⁻¹ ^ 2 *
        Δ ψ (s⁻¹ • w))) := by
    intro w
    have hg : ContDiff ℝ 2 (fun t ↦ ψ (s⁻¹ • t)) :=
      hψ₂.comp (contDiff_id.const_smul s⁻¹)
    rw [show mollifierDilate ψ s = s⁻¹ ^ d • (fun t ↦ ψ (s⁻¹ • t)) by
      funext t
      simp only [mollifierDilate, zpow_neg, zpow_natCast, inv_pow, Pi.smul_apply, smul_eq_mul],
      laplacian_smul _ hg.contDiffAt]
    congr 2
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_const_smul _ hψ₂]
    simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
  have hDc : ContinuousOn (fun p : ℝ × Vec d ↦ D p.1 p.2)
      (Set.Ioi 0 ×ˢ closure Q) := by
    have hs : ContinuousOn (fun p : ℝ × Vec d ↦ p.1⁻¹) (Set.Ioi 0 ×ˢ closure Q) :=
      continuous_fst.continuousOn.inv₀ (fun p hp ↦ (Set.mem_Ioi.1 hp.1).ne')
    have harg : Continuous (fun p : ℝ × Vec d ↦ toEuc (x - p.2)) :=
      toEuc.continuous.comp (continuous_const.sub continuous_snd)
    refine ContinuousOn.congr
      (continuous_fst.continuousOn.mul ((hs.pow d).mul ((hs.pow 2).mul
        (hL.comp_continuousOn
          (hs.smul harg.continuousOn))))) ?_
    intro p hp
    exact hD p.1 _
  let S := Set.Ioo (r / 2) (2 * r)
  have hS : S ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self hr) (by linarith)
  have hne (s : ℝ) (hs : s ∈ S) : 0 < s := (half_pos hr).trans hs.1
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hQ.isCompact_closure).exists_bound_of_continuousOn
    (hDc.mono (fun p hp ↦ ⟨(half_pos hr).trans_le hp.1.1, hp.2⟩) :
      ContinuousOn (fun p : ℝ × Vec d ↦ D p.1 p.2) (Set.Icc (r / 2) (2 * r) ×ˢ closure Q))
  have hx : Continuous (fun y : Vec d ↦ toEuc (x - y)) :=
    toEuc.continuous.comp (continuous_const.sub continuous_id)
  have hK (s : ℝ) : Continuous (K s) :=
    continuous_const.mul (hφ.continuous.comp (hx.const_smul s⁻¹))
  have hDr : Continuous (D r) := by
    rw [show D r = fun y ↦ r * (r⁻¹ ^ d * (r⁻¹ ^ 2 *
      Δ ψ (r⁻¹ • toEuc (x - y)))) from funext (fun y ↦ hD r _)]
    exact continuous_const.mul (continuous_const.mul (continuous_const.mul
      (hL.comp
        (hx.const_smul r⁻¹))))
  obtain ⟨A, hA⟩ := hQ.isCompact_closure.exists_bound_of_continuousOn (hK r).continuousOn
  have hi : Integrable (fun y ↦ V y * K r y) (volume.restrict Q) := by
    refine (hV.norm.const_mul A).mono' (hV.aestronglyMeasurable.mul (hK r).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hA)] with y hy
    rw [norm_mul, mul_comm A]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hBae : ∀ᵐ y ∂volume.restrict Q, y ∈ closure Q :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := S)
    (F := fun s y ↦ V y * K s y) (F' := fun s y ↦ V y * D s y) hS
    (.of_forall fun s ↦ hV.aestronglyMeasurable.mul (hK s).aestronglyMeasurable) hi
    (hV.aestronglyMeasurable.mul hDr.aestronglyMeasurable)
    (bound := fun y ↦ B * ‖V y‖) ?_ (hV.norm.const_mul B) ?_).2
  · filter_upwards [hBae] with y hy s hs
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (s, y) ⟨Set.Ioo_subset_Icc_self hs, hy⟩) (norm_nonneg _)
  · exact .of_forall fun y s hs ↦ (hderiv s (hne s hs) _).const_mul (V y)

/-- Scale differentiation when the dilated kernel's closed support ball
is contained in the cube. -/
theorem one_shell_tensor_hasDerivAt_mollification_of_support (z : Vec d) (m : ℤ)
    (j : ShellField d) (e : Vec d) (i : Fin d) (x : Vec d)
    {r : ℝ} (hr : 0 < r) (hx : euclideanClosedBall x (r * (1 / 16)) ⊆ cube z m) :
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    HasDerivAt
      (fun s ↦ ∫ y in cube z m, matVecMul (oneShellTensor z m j y) e i *
        mollifierDilate φ s (toEuc (x - y)))
      (-(r * ∫ y in cube z m, (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun t ↦ matVecMul (j t) e k) y) * mollifierDilate ψ r (toEuc (x - y)))) r := by
  intro φ ψ
  let Q := cube z m
  let V := fun y ↦ matVecMul (oneShellTensor z m j y) e i
  have hb := (Model.cube_isDomain z m).2.1
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hV : IntegrableOn V Q := by
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    exact ((p.comp_memLp' (Lp.memLp (hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (oneShellSolution z m j e))))).ae_eq
        ((oneShellTensor_mulVec_ae z m j e).mono fun y hy ↦ congrFun hy.symm i)).integrable one_le_two
  have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hsφ : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hd := radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hsφ
    (fun _ _ h ↦ radialKernelScaled_radial d h)
    (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))
  have hψ := shell_primitive_contDiff φ hφ hd.1
  have h := shell_kernel_integral_hasDerivAt hb hV hφ hψ (fun s hs w ↦ (hd.2 s hs w).1) x hr
  let P := fun y : Vec d ↦ mollifierDilate ψ r (toEuc y)
  let K := fun y : Vec d ↦ P (x - y)
  have hP : ContDiff ℝ ∞ P := by
    unfold P mollifierDilate
    exact contDiff_const.mul (hψ.comp (toEuc.contDiff.const_smul r⁻¹))
  have hK : ContDiff ℝ ∞ K := hP.comp (contDiff_const.sub contDiff_id)
  have hKS : tsupport K ⊆ Q := by
    exact (shell_dilated_test_support hr (shell_primitive_support (by norm_num) φ
      (fun w hw ↦ radialKernelScaled_eq_zero_of_le_norm d (by norm_num) hw)) x).trans hx
  have hKC : HasCompactSupport K := HasCompactSupport.of_support_subset_isCompact
    hb.isCompact_closure ((subset_tsupport K).trans (hKS.trans subset_closure))
  have hLap (y : Vec d) :
      euclideanCoordLaplacian K y = Δ (mollifierDilate ψ r) (toEuc (x - y)) := by
    rw [show K = (fun t ↦ P (x - t)) from rfl, euclideanCoordLaplacian_comp_const_sub hP]
    have hl := euclideanCoordLaplacian_eq_laplacian_comp_toEuc_symm (hP.of_le (by simp))
      (toEuc (x - y))
    rw [ContinuousLinearEquiv.symm_apply_apply] at hl
    rw [hl]
    have hE : P ∘ toEuc.symm = mollifierDilate ψ r := by
      funext t
      simp [P]
    rw [hE]
  have he : (∫ y in Q, V y * (r * Δ (mollifierDilate ψ r) (toEuc (x - y)))) =
      -(r * ∫ y in Q, (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun t ↦ matVecMul (j t) e k) y) * K y) := by
    simp_rw [← hLap, mul_left_comm (V _)]
    rw [integral_const_mul, one_shell_tensor_distributional_laplacian z m j e i K hK hKC hKS, mul_neg]
  exact he ▸ h

/-- Equation (4.15). Differentiating a radially mollified shell gradient in the radius gives the
negative convolution of the gradient of the shell divergence with the dilated primitive, times the
radius. The spatial integrals are restricted to the cube because the kernels used in the identity
are supported inside it. -/
theorem one_shell_tensor_hasDerivAt_mollification (z : Vec d) (m : ℤ)
    (j : ShellField d) (e : Vec d) (i : Fin d) (x : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    HasDerivAt
      (fun s ↦ ∫ y in cube z m, matVecMul (oneShellTensor z m j y) e i *
        mollifierDilate φ s (toEuc (x - y)))
      (-(r * ∫ y in cube z m, (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun t ↦ matVecMul (j t) e k) y) * mollifierDilate ψ r (toEuc (x - y)))) r :=
  one_shell_tensor_hasDerivAt_mollification_of_support z m j e i x hr
    ((euclideanClosedBall_subset_euclideanBall (by positivity)
      (by nlinarith : r * (1 / 16) < 1 / 8)).trans hx)

end AZCondensed
