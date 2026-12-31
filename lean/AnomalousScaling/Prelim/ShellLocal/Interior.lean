module

public import AnomalousScaling.Prelim.ShellLocal.Kernel
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import Homogenization.Sobolev.Foundations.CubePoisson.Solver
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The gradient of a weak solution of `-Δu = g` with bounded `g`

For `u ∈ H¹(U)` solving `-Δu = g`, the mollification of `∂ᵢu` at scale `s` has derivative in `s`
equal to an average of `g` which is bounded uniformly in `s` (`mollify_sub_eq_integral`).  Hence
`shellRep`, the mollification at scale `ρ` minus the integral of these averages down to scale zero,
does not depend on `ρ`, is continuous and is a representative of `∇u`.  The two bounds of
(e.pre.local), `05-preliminaries.tex:490–495`, follow: the scale integral is split at
`s = |x - x'|`.
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology Convolution

namespace AnomalousScaling.Prelim.ShellLocal

variable {d : ℕ}

private theorem coordDeriv_eq_zero_of_one_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z, 1 ≤ vecNormSq z → f z = 0) (i : Fin d) {z : Vec d} (hz : 1 ≤ vecNormSq z) :
    euclideanCoordDeriv i f z = 0 := by
  have hopen : IsOpen {w : Vec d | 1 < vecNormSq w} :=
    isOpen_lt continuous_const (by unfold vecNormSq vecDot; fun_prop)
  have hzero : ∀ a : ℝ, 1 < a → euclideanCoordDeriv i f (a • z) = 0 := by
    intro a ha
    have hmem : a • z ∈ {w : Vec d | 1 < vecNormSq w} := by
      change 1 < vecNormSq (a • z)
      rw [vecNormSq_smul]
      exact one_lt_mul_of_lt_of_le (one_lt_pow₀ ha two_ne_zero) hz
    have heq : f =ᶠ[𝓝 (a • z)] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hmem] with w hw using hs w (le_of_lt hw)
    simp [euclideanCoordDeriv, heq.fderiv_eq]
  have hc : Continuous fun a : ℝ => euclideanCoordDeriv i f (a • z) :=
    (contDiff_euclideanCoordDeriv hf i).continuous.comp (by fun_prop)
  have h1 : Tendsto (fun a : ℝ => euclideanCoordDeriv i f (a • z)) (𝓝[>] 1)
      (𝓝 (euclideanCoordDeriv i f z)) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with a ha using (hzero a ha).symm))

/-- The vector kernel `Qᵢ = ∂ᵢP` which averages the forcing. -/
@[expose] noncomputable def forceKernel (d : ℕ) (i : Fin d) : Vec d → ℝ :=
  euclideanCoordDeriv i (shellPrimitive d)

theorem contDiff_forceKernel (i : Fin d) : ContDiff ℝ ∞ (forceKernel d i) :=
  contDiff_euclideanCoordDeriv contDiff_shellPrimitive i

theorem forceKernel_eq_zero (i : Fin d) {z : Vec d} (hz : 1 ≤ vecNormSq z) :
    forceKernel d i z = 0 :=
  coordDeriv_eq_zero_of_one_le contDiff_shellPrimitive (fun _ h => shellPrimitive_eq_zero h) i hz

/-- The derivatives of the mollifier, which represent second derivatives. -/
@[expose] noncomputable def derivKernel (d : ℕ) (j : Fin d) : Vec d → ℝ :=
  euclideanCoordDeriv j (shellKernel d)

theorem contDiff_derivKernel (j : Fin d) : ContDiff ℝ ∞ (derivKernel d j) :=
  contDiff_euclideanCoordDeriv contDiff_shellKernel j

theorem derivKernel_eq_zero (j : Fin d) {z : Vec d} (hz : 1 ≤ vecNormSq z) :
    derivKernel d j z = 0 :=
  coordDeriv_eq_zero_of_one_le contDiff_shellKernel (fun _ h => shellKernel_eq_zero h) j hz

/-- The kernel of the derivative of the mollification in its scale. -/
private noncomputable def scaleKernel (d : ℕ) (z : Vec d) : ℝ :=
  ∑ j : Fin d, euclideanCoordDeriv j (forceKernel d j) z

private theorem continuous_scaleKernel : Continuous (scaleKernel d) :=
  continuous_finsetSum _ fun j _ =>
    (contDiff_euclideanCoordDeriv (contDiff_forceKernel j) j).continuous

private theorem scaleKernel_eq_zero {z : Vec d} (hz : 1 ≤ vecNormSq z) : scaleKernel d z = 0 :=
  Finset.sum_eq_zero fun j _ =>
    coordDeriv_eq_zero_of_one_le (contDiff_forceKernel j) (fun _ h => forceKernel_eq_zero j h) j hz

private theorem scaleKernel_eq (z : Vec d) :
    scaleKernel d z = -(d * shellKernel d z) - fderiv ℝ (shellKernel d) z z := by
  have hK : DifferentiableAt ℝ (shellKernel d) z :=
    contDiff_shellKernel.differentiable (by simp) z
  have hj : ∀ j : Fin d, euclideanCoordDeriv j (forceKernel d j) z =
      -(shellKernel d z) - z j * fderiv ℝ (shellKernel d) z (basisVec j) := by
    intro j
    have hfun : forceKernel d j = fun w => -(w j) * shellKernel d w :=
      funext fun w => euclideanCoordDeriv_shellPrimitive j w
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) j z).neg).mul hK.hasFDerivAt
    rw [hfun, euclideanCoordDeriv, show fderiv ℝ (fun w : Vec d => -(w j) * shellKernel d w) z = _
      from h.fderiv]
    simp [basisVec_apply]
    ring
  have hz : fderiv ℝ (shellKernel d) z z =
      ∑ j : Fin d, z j * fderiv ℝ (shellKernel d) z (basisVec j) := by
    conv_lhs => arg 2; rw [show z = ∑ j : Fin d, z j • basisVec j by
      ext k; simp [Finset.sum_apply, basisVec_apply]]
    simp [map_sum, map_smul]
  simp only [scaleKernel, hj]
  rw [Finset.sum_sub_distrib, hz]
  simp

private theorem hasDerivAt_rescaledKernel (w : Vec d) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ d)⁻¹ * shellKernel d (s⁻¹ • w))
      ((s ^ d)⁻¹ * s⁻¹ * scaleKernel d (s⁻¹ • w)) s := by
  have hpow : HasDerivAt (fun s : ℝ => (s ^ d)⁻¹) (-(d : ℝ) * (s ^ d)⁻¹ * s⁻¹) s := by
    have h := (hasDerivAt_pow d s).fun_inv (pow_ne_zero d hs)
    refine h.congr_deriv ?_
    rcases d with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
      ring
  have hK := ((contDiff_shellKernel (d := d)).differentiable (by simp) (s⁻¹ • w)).hasFDerivAt
  have h := hpow.mul (hK.comp_hasDerivAt s ((hasDerivAt_inv hs).smul_const w))
  refine h.congr_deriv ?_
  have hlin : fderiv ℝ (shellKernel d) (s⁻¹ • w) (-(s ^ 2)⁻¹ • w) =
      -s⁻¹ * fderiv ℝ (shellKernel d) (s⁻¹ • w) (s⁻¹ • w) := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin, scaleKernel_eq, Function.comp_apply]
  ring

variable {U : Set (Vec d)}

/-- The `i`-th gradient component, extended by zero. -/
@[expose] noncomputable def gradExt (u : H1Function U) (i : Fin d) : Vec d → ℝ :=
  U.indicator fun y => u.grad y i

theorem memLp_gradExt (hU : IsOpen U) (u : H1Function U) (i : Fin d) :
    MemLp (gradExt u i) 2 volume :=
  (memLp_indicator_iff_restrict hU.measurableSet).2 (u.gradMemL2 i)

theorem locallyIntegrable_gradExt (hU : IsOpen U) (u : H1Function U) (i : Fin d) :
    LocallyIntegrable (gradExt u i) :=
  (memLp_gradExt hU u i).locallyIntegrable one_le_two

/-- Testing the equation with `∂ᵢφ`. -/
private theorem integral_grad_mul_laplacian [NeZero d] {u : H1Function U} {g : Vec d → ℝ}
    (heq : WeakPoissonEquationOn U u g) (i : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    ∫ y in U, u.grad y i * (∑ j : Fin d,
        euclideanCoordDeriv j (euclideanCoordDeriv j φ) y) =
      ∫ y in U, g y * euclideanCoordDeriv i φ y := by
  have hD : ∀ {f : Vec d → ℝ}, ContDiff ℝ ∞ f → ∀ j, ContDiff ℝ ∞ (euclideanCoordDeriv j f) :=
    fun hf j => contDiff_euclideanCoordDeriv hf j
  have hDc : ∀ {f : Vec d → ℝ}, HasCompactSupport f → ∀ j,
      HasCompactSupport (euclideanCoordDeriv j f) :=
    fun hf j => hasCompactSupport_euclideanCoordDeriv hf j
  have hDs : ∀ {f : Vec d → ℝ}, tsupport f ⊆ U → ∀ j, tsupport (euclideanCoordDeriv j f) ⊆ U :=
    fun hf j => (tsupport_euclideanCoordDeriv_subset_tsupport j _).trans hf
  have hint : ∀ (k : Fin d) {f : Vec d → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun y => u.grad y k * f y) (volume.restrict U) := fun k f hf hfc =>
    (u.gradMemL2 k).integrable_mul (q := 2) ((hf.memLp_of_hasCompactSupport hfc).restrict U)
  have hswap : ∀ j : Fin d,
      ∫ y in U, u.grad y i * euclideanCoordDeriv j (euclideanCoordDeriv j φ) y =
        ∫ y in U, u.grad y j * euclideanCoordDeriv j (euclideanCoordDeriv i φ) y := by
    intro j
    have h1 := u.hasWeakGradient i _ (hD (hD hφ j) j) (hDc (hDc hc j) j) (hDs (hDs hsub j) j)
    have h2 := u.hasWeakGradient j _ (hD (hD hφ i) j) (hDc (hDc hc i) j) (hDs (hDs hsub i) j)
    have hcomm : euclideanCoordDeriv i (euclideanCoordDeriv j (euclideanCoordDeriv j φ)) =
        euclideanCoordDeriv j (euclideanCoordDeriv j (euclideanCoordDeriv i φ)) := by
      have ha : euclideanCoordDeriv i (euclideanCoordDeriv j (euclideanCoordDeriv j φ)) =
          euclideanCoordDeriv j (euclideanCoordDeriv i (euclideanCoordDeriv j φ)) :=
        euclideanCoordSecondDeriv_comm_fun (hD hφ j) j i
      have hb : euclideanCoordDeriv i (euclideanCoordDeriv j φ) =
          euclideanCoordDeriv j (euclideanCoordDeriv i φ) :=
        euclideanCoordSecondDeriv_comm_fun hφ j i
      rw [ha, hb]
    exact neg_injective (h1.symm.trans ((congrArg (fun f : Vec d → ℝ =>
      ∫ y in U, u.toFun y * f y) hcomm).trans h2))
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint i (hD (hD hφ j) j).continuous (hDc (hDc hc j) j)]
  simp_rw [hswap]
  rw [← integral_finsetSum _ fun j _ => hint j (hD (hD hφ i) j).continuous (hDc (hDc hc i) j)]
  exact heq _ (hD hφ i) (hDc hc i) (hDs hsub i)

/-- The scale derivative of the mollified gradient is an average of the forcing. -/
private theorem scaleAvg_scaleKernel_eq [NeZero d] (hU : IsOpen U) {u : H1Function U}
    {g : Vec d → ℝ} (heq : WeakPoissonEquationOn U u g) (i : Fin d) {s : ℝ} (hs : 0 < s)
    {x : Vec d} (hx : Metric.closedBall x s ⊆ U) :
    s⁻¹ * scaleAvg (scaleKernel d) (gradExt u i) s x = scaleAvg (forceKernel d i) g s x := by
  set φ : Vec d → ℝ := fun y => shellPrimitive d (s⁻¹ • (y - x)) with hφdef
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_shellPrimitive.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hsupp : Function.support φ ⊆ Metric.closedBall x s := fun y hy =>
    Metric.ball_subset_closedBall (euclideanBall_subset_metricBall hs
      (mem_euclideanBall_of_ne_zero (fun _ h => shellPrimitive_eq_zero h) hs hy))
  have hts : tsupport φ ⊆ Metric.closedBall x s := closure_minimal hsupp Metric.isClosed_closedBall
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x s).of_isClosed_subset (isClosed_tsupport φ) hts
  have hchain : ∀ (f : Vec d → ℝ), ContDiff ℝ ∞ f → ∀ j : Fin d,
      euclideanCoordDeriv j (fun y => f (s⁻¹ • (y - x))) =
        fun y => s⁻¹ * euclideanCoordDeriv j f (s⁻¹ • (y - x)) := by
    intro f hf j
    funext y
    have h := ((hf.differentiable (by simp) (s⁻¹ • (y - x))).hasFDerivAt).comp y
      (((hasFDerivAt_id y).sub_const x).const_smul s⁻¹)
    rw [euclideanCoordDeriv, show fderiv ℝ (fun y => f (s⁻¹ • (y - x))) y = _ from h.fderiv]
    simp [euclideanCoordDeriv]
  have h1 : ∀ j : Fin d, euclideanCoordDeriv j φ =
      fun y => s⁻¹ * forceKernel d j (s⁻¹ • (y - x)) :=
    fun j => hchain _ contDiff_shellPrimitive j
  have h2 : ∀ j : Fin d, ∀ y, euclideanCoordDeriv j (euclideanCoordDeriv j φ) y =
      s⁻¹ * (s⁻¹ * euclideanCoordDeriv j (forceKernel d j) (s⁻¹ • (y - x))) := by
    intro j y
    have h := hchain _ (contDiff_forceKernel j) j
    rw [h1 j, euclideanCoordDeriv, fderiv_const_mul, smul_apply, smul_eq_mul]
    · exact congrArg (s⁻¹ * ·) (congrFun h y)
    · exact ((contDiff_forceKernel j).differentiable (by simp) _).comp y (by fun_prop)
  have htest := integral_grad_mul_laplacian heq i hφ hc (hts.trans hx)
  simp_rw [h2, ← Finset.mul_sum] at htest
  rw [h1 i] at htest
  have hleft : ∫ y in U, u.grad y i * (s⁻¹ * (s⁻¹ * scaleKernel d (s⁻¹ • (y - x)))) =
      s⁻¹ * s⁻¹ * ∫ y, scaleKernel d (s⁻¹ • (y - x)) * gradExt u i y := by
    rw [← integral_indicator hU.measurableSet, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · simp [gradExt, hy]
      ring
    · simp [gradExt, hy]
  have hright : ∫ y in U, g y * (s⁻¹ * forceKernel d i (s⁻¹ • (y - x))) =
      s⁻¹ * ∫ y, forceKernel d i (s⁻¹ • (y - x)) * g y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_const_mul]
    · exact integral_congr_ae (.of_forall fun y => by ring)
    · intro y hy
      have : forceKernel d i (s⁻¹ • (y - x)) = 0 := by
        by_contra hne
        exact hy (hx (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall hs
          (mem_euclideanBall_of_ne_zero (fun _ h => forceKernel_eq_zero i h) hs hne))))
      rw [this, mul_zero, mul_zero]
  change (∫ y in U, u.grad y i * (s⁻¹ * (s⁻¹ * scaleKernel d (s⁻¹ • (y - x))))) = _ at htest
  rw [hleft, hright, mul_assoc] at htest
  have h3 := mul_left_cancel₀ (inv_ne_zero hs.ne') htest
  simp only [scaleAvg, mul_assoc, integral_const_mul]
  rw [← h3]
  ring

/-- Mollifications of `∂ᵢu` at two scales differ by the averages of the forcing between them. -/
private theorem mollify_sub_eq_integral [NeZero d] (hU : IsOpen U) {u : H1Function U}
    {g : Vec d → ℝ} (heq : WeakPoissonEquationOn U u g) (i : Fin d) {σ ρ : ℝ} (hσ : 0 < σ)
    (hσρ : σ ≤ ρ) {x : Vec d} (hx : Metric.closedBall x ρ ⊆ U) :
    scaleAvg (shellKernel d) (gradExt u i) ρ x - scaleAvg (shellKernel d) (gradExt u i) σ x =
      ∫ s in σ..ρ, scaleAvg (forceKernel d i) g s x := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hG := locallyIntegrable_gradExt hU u i
  obtain ⟨B, hB⟩ := continuous_scaleKernel.bounded_above_of_compact_support
    (hasCompactSupport_of_eq_zero_of_one_le (d := d) fun _ h => scaleKernel_eq_zero h)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let F : ℝ → Vec d → ℝ := fun s y =>
    (s ^ d)⁻¹ * s⁻¹ * scaleKernel d (s⁻¹ • (y - x)) * gradExt u i y
  have hF : Integrable (Function.uncurry F) ((volume.restrict (uIoc σ ρ)).prod volume) := by
    have hbound : Integrable (fun p : ℝ × Vec d => (σ ^ d)⁻¹ * σ⁻¹ * B *
        (Metric.closedBall x ρ).indicator (fun y => ‖gradExt u i y‖) p.2)
        ((volume.restrict (uIoc σ ρ)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => (σ ^ d)⁻¹ * σ⁻¹ * B) (volume.restrict (uIoc σ ρ)) :=
        integrableOn_const (by rw [uIoc_of_le hσρ]; exact measure_Ioc_lt_top.ne)
      exact h1.mul_prod (IntegrableOn.integrable_indicator
        (hG.integrableOn_isCompact (isCompact_closedBall x ρ)).norm
        Metric.isClosed_closedBall.measurableSet)
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (uIoc σ ρ)).prod volume) := by
      refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
        (memLp_gradExt hU u i).aestronglyMeasurable.comp_snd
      have hk := (continuous_scaleKernel (d := d)).measurable
      fun_prop
    refine hbound.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × Vec d ∂(volume.restrict (uIoc σ ρ)).prod volume, p.1 ∈ uIoc σ ρ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hae] with p hp
    obtain ⟨s, y⟩ := p
    rw [uIoc_of_le hσρ] at hp
    have hs : 0 < s := hσ.trans hp.1
    change ‖F s y‖ ≤ _
    by_cases h0 : scaleKernel d (s⁻¹ • (y - x)) = 0
    · simp only [F, h0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    have hy : y ∈ Metric.closedBall x ρ :=
      Metric.closedBall_subset_closedBall hp.2 (Metric.ball_subset_closedBall
        (euclideanBall_subset_metricBall hs
          (mem_euclideanBall_of_ne_zero (fun _ h => scaleKernel_eq_zero h) hs h0)))
    rw [indicator_of_mem hy]
    simp only [F, norm_mul]
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ d)⁻¹),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹)]
    have hp1 : σ ≤ s := hp.1.le
    gcongr
    exact hB _
  have hpoint : ∀ y, ∫ s in σ..ρ, F s y =
      (ρ ^ d)⁻¹ * shellKernel d (ρ⁻¹ • (y - x)) * gradExt u i y -
        (σ ^ d)⁻¹ * shellKernel d (σ⁻¹ • (y - x)) * gradExt u i y := by
    intro y
    have hne : ∀ s ∈ uIcc σ ρ, s ≠ 0 := fun s hs => by
      rw [uIcc_of_le hσρ] at hs
      exact (hσ.trans_le hs.1).ne'
    simp only [F]
    rw [intervalIntegral.integral_mul_const, ← sub_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hasDerivAt_rescaledKernel (y - x) (hne s hs))]
    refine ContinuousOn.intervalIntegrable ?_
    have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (uIcc σ ρ) := continuousOn_id.inv₀ hne
    exact (((continuousOn_id.pow d).inv₀ fun s hs => pow_ne_zero _ (hne s hs)).mul hinv).mul
      (continuous_scaleKernel.comp_continuousOn (hinv.smul continuousOn_const))
  unfold scaleAvg
  rw [← integral_sub
      (integrable_scaleAvg contDiff_shellKernel.continuous (fun _ h => shellKernel_eq_zero h) hG
        hρ x)
      (integrable_scaleAvg contDiff_shellKernel.continuous (fun _ h => shellKernel_eq_zero h) hG
        hσ x)]
  simp_rw [← hpoint]
  rw [← intervalIntegral_integral_swap hF]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hσρ] at hs
  have hs0 : 0 < s := hσ.trans_le hs.1
  have h := scaleAvg_scaleKernel_eq hU heq i hs0
    ((Metric.closedBall_subset_closedBall hs.2).trans hx)
  unfold scaleAvg at h
  change ∫ y, F s y = _
  rw [← h, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by simp only [F]; ring)

/-- The continuous representative of `∇u`, built from the mollification at scale `ρ`. -/
@[expose] noncomputable def shellRep (u : H1Function U) (g : Vec d → ℝ) (ρ : ℝ) (x : Vec d) :
    Vec d :=
  fun i => scaleAvg (shellKernel d) (gradExt u i) ρ x -
    ∫ s in (0 : ℝ)..ρ, scaleAvg (forceKernel d i) g s x

variable {g : Vec d → ℝ} {M : ℝ}

/-- The averages of a bounded forcing are integrable in the scale. -/
theorem intervalIntegrable_scaleAvg_forceKernel (hg : Measurable g) (hM : ∀ y, |g y| ≤ M)
    (i : Fin d) (x : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => scaleAvg (forceKernel d i) g s x) volume a b := by
  rw [intervalIntegrable_iff]
  have hmeas : StronglyMeasurable fun s : ℝ => scaleAvg (forceKernel d i) g s x := by
    refine StronglyMeasurable.integral_prod_right (f := fun s y =>
      (s ^ d)⁻¹ * forceKernel d i (s⁻¹ • (y - x)) * g y) (Measurable.stronglyMeasurable ?_)
    have hk := (contDiff_forceKernel (d := d) i).continuous.measurable
    unfold Function.uncurry
    fun_prop
  refine IntegrableOn.of_bound (by rw [uIoc]; exact measure_Ioc_lt_top)
    hmeas.aestronglyMeasurable (M * ∫ z, |forceKernel d i z|) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  exact abs_scaleAvg_le_of_bound (contDiff_forceKernel i).continuous
    (fun _ h => forceKernel_eq_zero i h) hM ((le_min ha hb).trans_lt hs.1) x

/-- The representative does not depend on the starting scale. -/
theorem shellRep_eq_of_le [NeZero d] (hU : IsOpen U) {u : H1Function U}
    (heq : WeakPoissonEquationOn U u g) (hg : Measurable g) (hM : ∀ y, |g y| ≤ M)
    {t ρ : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) {x : Vec d} (hx : Metric.closedBall x ρ ⊆ U) :
    shellRep u g ρ x = shellRep u g t x := by
  funext i
  have h := mollify_sub_eq_integral hU heq i ht htρ hx
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleAvg_forceKernel hg hM i x le_rfl ht.le)
    (intervalIntegrable_scaleAvg_forceKernel hg hM i x ht.le (ht.le.trans htρ))
  simp only [shellRep]
  rw [← hadd, ← h]
  ring

theorem continuous_shellRep (hU : IsOpen U) (u : H1Function U) (hg : Measurable g)
    (hM : ∀ y, |g y| ≤ M) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (shellRep u g ρ) := by
  refine continuous_pi fun i => Continuous.sub ?_ ?_
  · have hG := locallyIntegrable_gradExt hU u i
    have hK := contDiff_shellKernel (d := d)
    have hs : ∀ z : Vec d, 1 ≤ vecNormSq z → shellKernel d z = 0 := fun _ h => shellKernel_eq_zero h
    obtain ⟨L, hL⟩ := (hK.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_of_one_le hs) one_ne_zero
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x' ∈ Metric.closedBall x 1, euclideanBall x' ρ ⊆
        Metric.closedBall x R := by
      refine ⟨ρ + 1, fun x' hx' y hy => ?_⟩
      have h1 : ‖y - x'‖ ≤ ρ := mem_closedBall_iff_norm.1
        (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall hρ hy))
      rw [mem_closedBall_iff_norm] at hx' ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub y x' x).trans (add_le_add h1 hx')
    have hbound : ∀ x' ∈ Metric.closedBall x 1,
        ‖scaleAvg (shellKernel d) (gradExt u i) ρ x' -
          scaleAvg (shellKernel d) (gradExt u i) ρ x‖ ≤
          (ρ ^ d)⁻¹ * (L * (‖x' - x‖ / ρ)) * ∫ y in Metric.closedBall x R, |gradExt u i y| :=
      fun x' hx' => abs_scaleAvg_sub_le_setIntegral hK.continuous hs hL hG hρ
        (hG.integrableOn_isCompact (isCompact_closedBall _ _)) (hR x' hx')
        (hR x (Metric.mem_closedBall_self zero_le_one))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [Metric.closedBall_mem_nhds x one_pos] with x' hx' using hbound x' hx') ?_)
    have : Continuous fun x' : Vec d =>
        (ρ ^ d)⁻¹ * (L * (‖x' - x‖ / ρ)) * ∫ y in Metric.closedBall x R, |gradExt u i y| := by
      fun_prop
    simpa using this.tendsto x
  · obtain ⟨C, hC, h⟩ := exists_abs_scaleAvg_sub_le_of_bound
      ((contDiff_forceKernel (d := d) i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (fun _ h => forceKernel_eq_zero i h)
    have hcont : ∀ s, 0 < s → Continuous fun x => scaleAvg (forceKernel d i) g s x := by
      intro s hs
      refine (LipschitzWith.of_dist_le_mul (K := (C * M / s).toNNReal) fun x x' => ?_).continuous
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      refine (h g hg.aestronglyMeasurable M hM s hs x x').trans ?_
      calc
        _ ≤ C * M * (‖x - x'‖ / s) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = _ := by ring
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ => M * ∫ z, |forceKernel d i z|)
      (fun x => (intervalIntegrable_scaleAvg_forceKernel hg hM i x le_rfl
        hρ.le).def'.aestronglyMeasurable)
      (fun x => .of_forall fun s hs => ?_) intervalIntegrable_const (.of_forall fun s hs => ?_)
    · rw [uIoc_of_le hρ.le] at hs
      exact abs_scaleAvg_le_of_bound (contDiff_forceKernel i).continuous
        (fun _ h => forceKernel_eq_zero i h) hM hs.1 x
    · rw [uIoc_of_le hρ.le] at hs
      exact hcont s hs.1

/-- Mollification at scale zero recovers a locally integrable function almost everywhere. -/
private theorem ae_tendsto_mollify {h : Vec d → ℝ} (hh : LocallyIntegrable h) :
    ∀ᵐ x : Vec d, Tendsto (fun s => scaleAvg (shellKernel d) h s x) (𝓝[>] 0) (𝓝 (h x)) := by
  have hK := (contDiff_shellKernel (d := d)).continuous
  have hs : ∀ z : Vec d, 1 ≤ vecNormSq z → shellKernel d z = 0 := fun _ h => shellKernel_eq_zero h
  obtain ⟨B, hB⟩ := hK.bounded_above_of_compact_support (hasCompactSupport_of_eq_zero_of_one_le hs)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure (Vec d))
    hh 1] with x hx
  have hav := hx (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using
      Metric.mem_closedBall_self (by simpa using hs.le))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun s => B * 2 ^ d *
    ⨍ y in Metric.closedBall x s, ‖h y - h x‖) (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hav.const_mul (B * 2 ^ d))
  filter_upwards [self_mem_nhdsWithin] with s (h0 : 0 < s)
  have hsub : LocallyIntegrable fun y => h y - h x := hh.sub (locallyIntegrable_const _)
  have hone : scaleAvg (shellKernel d) (fun _ => h x) s x = h x := by
    unfold scaleAvg
    rw [integral_mul_const, integral_const_mul,
      integral_sub_right_eq_self (fun y => shellKernel d (s⁻¹ • y)) x,
      Measure.integral_comp_inv_smul_of_nonneg volume _ h0.le, Module.finrank_fin_fun,
      integral_shellKernel, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h0.ne'), one_mul]
  have hdiff : scaleAvg (shellKernel d) h s x - h x =
      scaleAvg (shellKernel d) (fun y => h y - h x) s x := by
    conv_lhs => arg 2; rw [← hone]
    unfold scaleAvg
    rw [← integral_sub (integrable_scaleAvg hK hs hh h0 x)
      (integrable_scaleAvg hK hs (locallyIntegrable_const _) h0 x)]
    simp_rw [mul_sub]
  have hvol : volume.real (Metric.closedBall x s) = 2 ^ d * s ^ d := by
    rw [measureReal_def, Real.volume_pi_closedBall x h0.le, ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin, mul_pow]
  rw [Real.norm_eq_abs, hdiff, setAverage_eq, smul_eq_mul, hvol]
  refine (abs_scaleAvg_le_setIntegral hs (fun z => hB z) h0
    (hsub.integrableOn_isCompact (isCompact_closedBall x s))
    ((euclideanBall_subset_metricBall h0).trans Metric.ball_subset_closedBall)).trans_eq ?_
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  simp only [Real.norm_eq_abs]
  field_simp

/-- `shellRep` is a representative of the gradient. -/
theorem ae_shellRep_eq_grad [NeZero d] (hU : IsOpen U) {u : H1Function U}
    (heq : WeakPoissonEquationOn U u g) (hg : Measurable g) (hM : ∀ y, |g y| ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x : Vec d, Metric.closedBall x ρ ⊆ U → shellRep u g ρ x = u.grad x := by
  filter_upwards [ae_all_iff.2 fun i => ae_tendsto_mollify (locallyIntegrable_gradExt hU u i)]
    with x hx hball
  funext i
  have hxU : x ∈ U := hball (Metric.mem_closedBall_self hρ.le)
  have hforce : Tendsto (fun s => ∫ r in (0 : ℝ)..s, scaleAvg (forceKernel d i) g r x)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => (M * ∫ z, |forceKernel d i z|) * |s - 0|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le hs.le] at hr
      exact abs_scaleAvg_le_of_bound (contDiff_forceKernel i).continuous
        (fun _ h => forceKernel_eq_zero i h) hM hr.1 x
    · have : Continuous fun s : ℝ => (M * ∫ z, |forceKernel d i z|) * |s - 0| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (hx i).sub hforce
  rw [sub_zero, show gradExt u i x = u.grad x i from indicator_of_mem hxU _] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Ioc_mem_nhdsGT hρ] with s hs
  exact congrFun (shellRep_eq_of_le hU heq hg hM hs.1 hs.2 hball) i

/-- Where the forcing vanishes, the representative is the mollification near the point, and it is
differentiable there with the derivative falling on the kernel. -/
theorem shellRep_of_forcing_eq_zero (hU : IsOpen U) (u : H1Function U) {t : ℝ} (ht : 0 < t)
    {x : Vec d} (h0 : ∀ᵐ y : Vec d, y ∈ euclideanBall x (2 * t) → g y = 0) (i : Fin d) :
    shellRep u g t x i = scaleAvg (shellKernel d) (gradExt u i) t x ∧
      DifferentiableAt ℝ (fun x => shellRep u g t x i) x ∧
      ∀ j : Fin d, fderiv ℝ (fun x => shellRep u g t x i) x (basisVec j) =
        -t⁻¹ * scaleAvg (derivKernel d j) (gradExt u i) t x := by
  have hnear : ∀ x', ‖HilbertVec.ofVec (x' - x)‖ < t →
      shellRep u g t x' i = scaleAvg (shellKernel d) (gradExt u i) t x' := by
    intro x' hx'
    have hzero : ∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) g s x' = 0 := by
      refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
      rw [uIoc_of_le ht.le] at hs
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with y hy
      by_cases hQ : forceKernel d i (s⁻¹ • (y - x')) = 0
      · simp [hQ]
      have hy' := mem_euclideanBall_of_ne_zero (fun _ h => forceKernel_eq_zero i h) hs.1 hQ
      have hlt : ‖HilbertVec.ofVec (y - x')‖ < s := by
        change euclideanSqDist y x' < s ^ 2 at hy'
        rw [← euclideanNorm_eq_norm_ofVec]
        refine lt_of_pow_lt_pow_left₀ 2 hs.1.le ?_
        rwa [euclideanNorm_sq]
      have hg0 : g y = 0 := by
        refine hy ?_
        change euclideanSqDist y x < (2 * t) ^ 2
        have htri : euclideanNorm (y - x) < 2 * t := by
          rw [euclideanNorm_eq_norm_ofVec,
            show y - x = (y - x') + (x' - x) from (sub_add_sub_cancel _ _ _).symm]
          change ‖HilbertVec.ofVec (y - x') + HilbertVec.ofVec (x' - x)‖ < 2 * t
          refine (norm_add_le _ _).trans_lt ?_
          linarith [hs.2]
        have := pow_lt_pow_left₀ htri (euclideanNorm_nonneg _) two_ne_zero
        rwa [euclideanNorm_sq] at this
      simp [hg0]
    simp only [shellRep, hzero, sub_zero]
  have hev : (fun x' => shellRep u g t x' i) =ᶠ[𝓝 x]
      fun x' => scaleAvg (shellKernel d) (gradExt u i) t x' := by
    have hc : Continuous fun x' : Vec d => ‖HilbertVec.ofVec (x' - x)‖ := by
      exact ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).norm
    have h00 : ‖HilbertVec.ofVec (x - x)‖ < t := by
      rw [sub_self]
      change ‖(0 : HilbertVec d)‖ < t
      simpa using ht
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h00] with x' hx' using hnear x' hx'
  have hK := contDiff_shellKernel (d := d)
  have hs : ∀ z : Vec d, 1 ≤ vecNormSq z → shellKernel d z = 0 := fun _ h => shellKernel_eq_zero h
  set k : Vec d → ℝ := fun w => (t ^ d)⁻¹ * shellKernel d (t⁻¹ • w) with hk
  have hkc : ContDiff ℝ 1 k :=
    contDiff_const.mul ((hK.of_le (by simp)).comp (contDiff_id.const_smul t⁻¹))
  have hks : HasCompactSupport k :=
    ((hasCompactSupport_of_eq_zero_of_one_le hs).comp_smul (inv_ne_zero ht.ne')).mul_left
  have hconv : (fun x' => scaleAvg (shellKernel d) (gradExt u i) t x') =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradExt u i) := by
    funext x'
    rw [convolution_lsmul_swap]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hk, smul_eq_mul]
    rw [← shellKernel_neg, ← smul_neg, neg_sub]
  have hder := hks.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hkc
    (locallyIntegrable_gradExt hU u i) x
  rw [← hconv] at hder
  refine ⟨hnear x (by
      rw [sub_self]
      change ‖(0 : HilbertVec d)‖ < t
      simpa using ht), (hder.congr_of_eventuallyEq hev).differentiableAt, fun j => ?_⟩
  rw [(hder.congr_of_eventuallyEq hev).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply
      ((hks.fderiv ℝ).convolutionExists_left _ (hkc.continuous_fderiv one_ne_zero)
        (locallyIntegrable_gradExt hU u i) x).integrable]
  rw [← integral_sub_left_eq_self _ volume x]
  unfold scaleAvg
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hdk : fderiv ℝ k (x - y) (basisVec j) =
      -(t⁻¹ * ((t ^ d)⁻¹ * derivKernel d j (t⁻¹ • (y - x)))) := by
    have h := ((hK.differentiable (by simp) (t⁻¹ • (x - y))).hasFDerivAt.comp (x - y)
      ((hasFDerivAt_id (x - y)).const_smul t⁻¹)).const_mul (t ^ d)⁻¹
    have hodd : fderiv ℝ (shellKernel d) (t⁻¹ • (x - y)) =
        -fderiv ℝ (shellKernel d) (t⁻¹ • (y - x)) := by
      have h1 := (hK.differentiable (by simp) (-(t⁻¹ • (y - x)))).hasFDerivAt.comp
        (t⁻¹ • (y - x)) (hasFDerivAt_id (t⁻¹ • (y - x))).neg
      have h2 := h1.congr_of_eventuallyEq (f₁ := shellKernel d)
        (.of_forall fun w => (shellKernel_neg w).symm)
      rw [← neg_sub y x, smul_neg, h2.fderiv]
      ext v
      simp
    rw [show fderiv ℝ k (x - y) = _ from h.fderiv]
    simp [derivKernel, euclideanCoordDeriv, hodd]
    ring
  change fderiv ℝ k (x - y) (basisVec j) * gradExt u i (x - (x - y)) = _
  rw [sub_sub_cancel, hdk]
  ring

end AnomalousScaling.Prelim.ShellLocal
