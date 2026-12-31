module

public import Homogenization.Sobolev.WeakDerivatives
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Algsuperdiff.Section3.Provider.Corrector.MollifiedPrimitive
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderLapTransfer
import Homogenization.Sobolev.H1.BasicLemmas

/-! # A primitive for a continuous weakly curl-free field on the whole space

Smooth convolutions have closed associated one-forms. Mathlib's Poincaré
lemma gives their primitives as segment integrals. Local uniform convergence
passes the derivative identity to the limiting segment integral.
-/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
  (mollify contDiff_mollify contDiff_mollifierKernel hasCompactSupport_mollifierKernel
    mollifierProfile mollifierMass mollifierMass_pos abs_mollify_sub_le norm_le_euclideanNorm
    euclideanNorm_nonneg mem_euclideanClosedBall_iff_euclideanNorm_le)
open Algsuperdiff.Section3.Provider.Corrector (kernelDeriv fderiv_convolution_apply)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (euclideanCoordDeriv_comp_const_sub)
open scoped Topology ENNReal Interval

namespace AZCondensed

variable {m : ℕ}

private theorem smooth_mollification_preserves_curl
    {G : Vec (m + 1) → Vec (m + 1)} (hG : Continuous G)
    (hcurl : ∀ (i k : Fin (m + 1)) (φ : Vec (m + 1) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, G y i * euclideanCoordDeriv k φ y) =
        ∫ y, G y k * euclideanCoordDeriv i φ y)
    {r : ℝ} (hr : 0 < r) (x : Vec (m + 1)) (i k : Fin (m + 1)) :
    euclideanCoordDeriv k (mollify m r (fun y ↦ G y i)) x =
      euclideanCoordDeriv i (mollify m r (fun y ↦ G y k)) x := by
  let ρ := fun y : Vec (m + 1) ↦ mollifierProfile m r
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm y)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_mollifierKernel hr
  have hρc : HasCompactSupport ρ := hasCompactSupport_mollifierKernel hr
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hconv (l : Fin (m + 1)) : mollify m r (fun y ↦ G y l) =
      fun z ↦ convolution ρ (fun y ↦ G y l) L volume z / mollifierMass m r := by
    funext z
    rw [mollify, ← convolution_flip]
    change (∫ y, G y l * ρ (y - z)) / mollifierMass m r =
      (∫ y, ρ (z - y) * G y l) / mollifierMass m r
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp [ρ]
      rw [Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm_sub_comm y z, mul_comm])
  have hderiv (l j : Fin (m + 1)) :
      euclideanCoordDeriv j (mollify m r (fun y ↦ G y l)) x =
      (∫ y, G y l * kernelDeriv ρ j (x - y)) / mollifierMass m r := by
    have hloc : LocallyIntegrable (fun y ↦ G y l) volume :=
      ((continuous_apply l).comp hG).locallyIntegrable
    have hcont := hρc.contDiff_convolution_left L hρ hloc
    rw [hconv]
    simp only [euclideanCoordDeriv, div_eq_mul_inv]
    rw [fderiv_mul_const ((hcont.differentiable (by simp)) x)]
    simp only [smul_apply, smul_eq_mul]
    rw [mul_comm (mollifierMass m r)⁻¹]
    rw [fderiv_convolution_apply hρc hρ hloc x j, ← convolution_flip, convolution_def]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm])
  let ψ := fun y ↦ ρ (x - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have h := hcurl i k ψ hψ hψc
  have he (l : Fin (m + 1)) (y : Vec (m + 1)) :
      euclideanCoordDeriv l ψ y = -kernelDeriv ρ l (x - y) :=
    euclideanCoordDeriv_comp_const_sub hρ x l y
  simp_rw [he, mul_neg, integral_neg] at h
  rw [hderiv, hderiv, neg_injective h]

private theorem uniformOn_continuous_mollification
    {G : Vec (m + 1) → Vec (m + 1)} (hG : Continuous G) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun x i ↦ mollify m ((1 / 2 : ℝ) ^ n)
      (fun y ↦ G y i) x) G atTop (Metric.closedBall 0 R) := by
  let K := Metric.closedBall (0 : Vec (m + 1)) (R + 1)
  have huc := IsCompact.uniformContinuousOn_of_continuous
    (isCompact_closedBall (0 : Vec (m + 1)) (R + 1)) hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := huc (ε / 2) (by positivity)
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [(tendsto_order.mp hr).2 δ hδ] with n hn x hx
  let r := (1 / 2 : ℝ) ^ n
  have hrpos : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : euclideanClosedBall x r ⊆ K := by
    intro y hy
    have hnorm := (mem_euclideanClosedBall_iff_euclideanNorm_le hrpos.le).mp hy
    rw [Metric.mem_closedBall] at hx ⊢
    have hdist : dist y x ≤ r := by
      rw [dist_eq_norm]
      exact (norm_le_euclideanNorm _).trans hnorm
    linarith [dist_triangle y x (0 : Vec (m + 1))]
  have hxK : x ∈ K := Metric.closedBall_subset_closedBall (by linarith) hx
  have hb (i : Fin (m + 1)) :
      |mollify m r (fun y ↦ G y i) x - G x i| ≤ ε / 2 := by
    apply abs_mollify_sub_le hrpos ((continuous_apply i).comp hG)
    intro y hy
    have hyK := hsub hy
    have hnorm := (mem_euclideanClosedBall_iff_euclideanNorm_le hrpos.le).mp hy
    have hd : dist y x < δ := by rw [dist_eq_norm]; exact ((norm_le_euclideanNorm _).trans hnorm).trans_lt hn
    have hh := hδG y hyK x hxK hd
    rw [dist_eq_norm] at hh
    change |G y i - G x i| ≤ ε / 2
    have hle : |G y i - G x i| ≤ ‖G y - G x‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (G y - G x) i)
    exact (hle.trans_lt hh).le
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).mpr ?_) (by linarith)
  intro i
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using hb i

/-- A continuous distributionally curl-free vector field on Euclidean space is
the gradient of a continuously differentiable scalar. -/
theorem continuous_weak_curl_segment_primitive
    {G : Vec (m + 1) → Vec (m + 1)} (hG : Continuous G)
    (hcurl : ∀ (i k : Fin (m + 1)) (φ : Vec (m + 1) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, G y i * euclideanCoordDeriv k φ y) =
        ∫ y, G y k * euclideanCoordDeriv i φ y) :
    let w := fun x : Vec (m + 1) ↦ ∫ᶜ y in Path.segment 0 x,
      (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin (m + 1))).symm (G y)
    Continuous w ∧ HasWeakGradientOn univ w G := by
  let E := Vec (m + 1)
  let e := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin (m + 1))
  let J := fun n : ℕ ↦ fun x : E ↦ fun i : Fin (m + 1) ↦
    mollify m ((1 / 2 : ℝ) ^ n) (fun y ↦ G y i) x
  let ωn := fun n x ↦ e.symm (J n x)
  let ω := fun x ↦ e.symm (G x)
  have hJ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (J n) := contDiff_pi.mpr fun i ↦
    contDiff_mollify (by positivity) ((continuous_apply i).comp hG).locallyIntegrable
  have hωn (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ωn n) :=
    e.symm.contDiff.comp (hJ n)
  have hω : Continuous ω := e.symm.continuous.comp hG
  have hωapply (x : E) (i : Fin (m + 1)) : ω x (basisVec i) = G x i :=
    congrFun (e.apply_symm_apply (G x)) i
  have hωnapply (n : ℕ) (x : E) (i : Fin (m + 1)) : ωn n x (basisVec i) = J n x i :=
    congrFun (e.apply_symm_apply (J n x)) i
  have hderiv (n : ℕ) (x : E) (i k : Fin (m + 1)) :
      (fderiv ℝ (ωn n) x (basisVec k)) (basisVec i) =
        euclideanCoordDeriv k (fun y ↦ J n y i) x := by
    let L := ContinuousLinearMap.apply ℝ ℝ (basisVec i : E)
    have h := L.hasFDerivAt.comp x (((hωn n).differentiable (by simp)) x).hasFDerivAt
    have heq : L ∘ ωn n = fun y ↦ J n y i := funext fun y ↦ hωnapply n y i
    rw [heq] at h
    exact (congrArg (fun T : E →L[ℝ] ℝ ↦ T (basisVec k)) h.fderiv).symm
  have hsym (n : ℕ) (x : E) (a b : E) :
      fderiv ℝ (ωn n) x a b = fderiv ℝ (ωn n) x b a := by
    have hb (v : E) : ∑ i : Fin (m + 1), v i • basisVec i = v := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply]
      simp
    conv_lhs => rw [← hb a, ← hb b]
    conv_rhs => rw [← hb b, ← hb a]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h := smooth_mollification_preserves_curl hG hcurl (r := (1 / 2 : ℝ) ^ n)
      (by positivity) x i k
    rw [hderiv n x i k, hderiv n x k i, h]
    ring
  let wₙ := fun n (x : E) ↦ ∫ᶜ y in Path.segment 0 x, ωn n y
  let w := fun x : E ↦ ∫ᶜ y in Path.segment 0 x, ω y
  have hwₙ (n : ℕ) (x : E) : HasFDerivAt (wₙ n) (ωn n x) x := by
    have hh := Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (convex_univ : Convex ℝ (univ : Set E))
      (fun y _ ↦ (((hωn n).differentiable (by simp)) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y _ a _ b _ ↦ hsym n y a b) (mem_univ (0 : E)) (mem_univ x)
    exact hh.hasFDerivAt Filter.univ_mem
  have hunif (R : ℝ) : TendstoUniformlyOn ωn ω atTop (Metric.closedBall 0 R) :=
    (e.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
      (uniformOn_continuous_mollification hG R))
  have hwlim (x : E) : Tendsto (fun n ↦ wₙ n x) atTop (nhds (w x)) := by
    have hi (v : E → E →L[ℝ] ℝ) (hv : Continuous v) : CurveIntegrable v (Path.segment 0 x) := by
      apply curveIntegrable_segment.mpr
      have hc : Continuous (fun t : ℝ ↦ v (AffineMap.lineMap (0 : E) x t) (x - 0)) :=
        (hv.comp AffineMap.lineMap_continuous).clm_apply continuous_const
      exact hc.intervalIntegrable _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : 0 < ε / (‖x‖ + 1) := div_pos hε (by positivity)
    have h := Metric.tendstoUniformlyOn_iff.mp (hunif ‖x‖) _ hη
    filter_upwards [h] with n hn
    rw [dist_eq_norm]
    change ‖(∫ᶜ y in Path.segment 0 x, ωn n y) - (∫ᶜ y in Path.segment 0 x, ω y)‖ < ε
    rw [← curveIntegral_sub (hi _ (hωn n).continuous) (hi _ hω)]
    have hb : ∀ y ∈ segment ℝ (0 : E) x, ‖(ωn n - ω) y‖ ≤ ε / (‖x‖ + 1) := by
      intro y hy
      have hyK : y ∈ Metric.closedBall (0 : E) ‖x‖ :=
        (convex_closedBall (0 : E) ‖x‖).segment_subset
          (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_zero_right]) hy
      have hh := hn y hyK
      rw [dist_comm, dist_eq_norm] at hh
      exact hh.le
    refine (norm_curveIntegral_segment_le hb).trans_lt ?_
    rw [sub_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖x‖ + 1)]
    nlinarith
  have hw (x : E) : HasFDerivAt w (ω x) x :=
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
      ((hunif (‖x‖ + 1)).mono Metric.ball_subset_closedBall)
      (fun n y _ ↦ hwₙ n y) (fun y _ ↦ hwlim y)
      (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hwc : ContDiff ℝ 1 w := contDiff_one_iff_hasFDerivAt.mpr ⟨ω, hω, hw⟩
  refine ⟨hwc.continuous, ?_⟩
  change HasWeakGradientOn univ w G
  have he : (fun x i ↦ fderiv ℝ w x (basisVec i)) = G := by
    funext x i
    rw [(hw x).fderiv, hωapply]
  rw [← he]
  exact HasWeakGradientOn.of_contDiff hwc

end AZCondensed
