module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Translated smooth kernels in square-integrable function space

Translation of a smooth compactly supported profile is smooth as a map into (L^2).
A pointwise Taylor bound becomes an (L^2) bound because nearby translates and their
derivatives are supported in one compact ball.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology NNReal

namespace MatrixChaos.Fields.Smooth

private abbrev Spatial (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem translate_memLp {f : Spatial d → V} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : Spatial d) :
    MemLp (fun z => f (x - z)) 2 volume :=
  (hf.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.subLeft x))

/-- The (L^2) class represented by (z mapsto f(x-z)). -/
noncomputable def translateLp {f : EuclideanSpace ℝ (Fin d) → V} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (translate_memLp hf hc x).toLp (fun z => f (x - z))

omit [NormedSpace ℝ V] in
theorem translateLp_ae_eval {f : EuclideanSpace ℝ (Fin d) → V} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    ⇑(translateLp hf hc x) =ᵐ[volume] fun z => f (x - z) := by
  unfold translateLp
  exact MemLp.coeFn_toLp _

private noncomputable def translateDerivative {f : Spatial d → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (x : Spatial d) : Spatial d →L[ℝ] Lp V 2 (volume : Measure (Spatial d)) :=
  ∑ i : Fin d, (PiLp.proj 2 (fun _ : Fin d => ℝ) i).smulRight
    (translateLp (hf.continuous_fderiv one_ne_zero |>.clm_apply continuous_const)
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) x)

private theorem translateDerivative_ae_eval {f : Spatial d → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (x v : Spatial d) :
    ⇑(translateDerivative hf hc x v) =ᵐ[volume] fun z => fderiv ℝ f (x - z) v := by
  simp only [translateDerivative, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hi (i : Fin d) : ⇑(v i • translateLp
      (hf.continuous_fderiv one_ne_zero |>.clm_apply continuous_const)
        (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) x) =ᵐ[volume]
      fun z => v i • fderiv ℝ f (x - z) (EuclideanSpace.single i 1) :=
    (Lp.coeFn_smul _ _).trans
      ((translateLp_ae_eval
        (f := fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) _ _ x).mono
        fun z h => congrArg (fun y : V => v i • y) h)
  filter_upwards [ae_all_iff.2 hi] with z hz
  rw [Finset.sum_apply]
  calc
    _ = ∑ i : Fin d, v i • fderiv ℝ f (x - z) (EuclideanSpace.single i 1) :=
      Finset.sum_congr rfl fun i _ => hz i
    _ = _ := by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v, map_sum]
      simp only [map_smul, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rfl

private theorem taylor_bound_of_lipschitz_fderiv {f : Spatial d → V}
    (hf : Differentiable ℝ f) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ f)) (u v : Spatial d) :
    ‖f (u + v) - f u - fderiv ℝ f u v‖ ≤ (L : ℝ) * ‖v‖ ^ 2 := by
  let g (w : Spatial d) := f w - fderiv ℝ f u w
  have hg (w : Spatial d) :
      HasFDerivAt g (fderiv ℝ f w - fderiv ℝ f u) w :=
    (hf w).hasFDerivAt.sub (ContinuousLinearMap.hasFDerivAt _)
  have hbound (w : Spatial d) (hw : w ∈ closedBall u ‖v‖) :
      ‖fderiv ℝ f w - fderiv ℝ f u‖ ≤ (L : ℝ) * ‖v‖ := by
    exact (hL.norm_sub_le w u).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw) L.coe_nonneg)
  have h := (convex_closedBall u ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (hg w).hasFDerivWithinAt) hbound
    (mem_closedBall_self (norm_nonneg v)) (show u + v ∈ closedBall u ‖v‖ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have heq : g (u + v) - g u = f (u + v) - f u - fderiv ℝ f u v := by
    dsimp only [g]
    rw [map_add]
    abel
  rw [heq, add_sub_cancel_left, mul_assoc, ← pow_two] at h
  exact h

private theorem exists_lipschitz_fderiv_of_compactSupport {f : Spatial d → V}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ A : ℝ≥0, LipschitzWith A (fderiv ℝ f) := by
  let g : Spatial d → Spatial d →L[ℝ] V := fderiv ℝ f
  have hg : ContDiff ℝ 1 g := hf.fderiv_right (m := 1) (by norm_num)
  have hc' : HasCompactSupport (fderiv ℝ g) :=
    HasCompactSupport.fderiv ℝ (HasCompactSupport.fderiv ℝ hc)
  have hbound : ∃ L : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ L :=
    HasCompactSupport.exists_bound_of_continuous (f := fderiv ℝ g) hc'
      (hg.continuous_fderiv one_ne_zero)
  obtain ⟨L, hL⟩ := hbound
  refine ⟨L.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable one_ne_zero) ?_⟩
  intro z
  exact NNReal.coe_le_coe.mp ((hL z).trans (Real.le_coe_toNNReal L))

private theorem hasFDerivAt_translateLp {f : Spatial d → V} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : Spatial d) :
    HasFDerivAt (translateLp hf.continuous hc)
      (translateDerivative (hf.of_le (by norm_num)) hc x) x := by
  let D := translateDerivative (hf.of_le (by norm_num)) hc x
  obtain ⟨A, hA⟩ := exists_lipschitz_fderiv_of_compactSupport hf hc
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let s := closedBall (0 : Spatial d) (‖x‖ + 1 + R)
  have hs : MeasurableSet s := isClosed_closedBall.measurableSet
  have hsf : (volume : Measure (Spatial d)) s ≠ ⊤ :=
    (isCompact_closedBall (0 : Spatial d) (‖x‖ + 1 + R)).measure_ne_top
  let I : Lp ℝ 2 (volume : Measure (Spatial d)) := indicatorConstLp 2 hs hsf 1
  have hsmall (v : Spatial d) (hv : ‖v‖ ≤ 1) :
      ‖translateLp hf.continuous hc (x + v) - translateLp hf.continuous hc x - D v‖ ≤
        ((A : ℝ) * ‖v‖ ^ 2) * ‖I‖ := by
    have hout (z : Spatial d) (hz : z ∉ s) :
        x - z ∉ tsupport f ∧ x + v - z ∉ tsupport f := by
      have hb (u : Spatial d) (hu : ‖u‖ ≤ ‖x‖ + 1) : u - z ∉ tsupport f := by
        intro h
        apply hz
        rw [mem_closedBall_zero_iff]
        calc
          ‖z‖ = ‖u - (u - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖u‖ + ‖u - z‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add hu (hR _ h)
      exact ⟨hb x (by linarith), hb (x + v) ((norm_add_le _ _).trans (add_le_add_right hv _))⟩
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hd := translateDerivative_ae_eval (hf.of_le (by norm_num)) hc x v
    filter_upwards [Lp.coeFn_sub (translateLp hf.continuous hc (x + v) -
        translateLp hf.continuous hc x) (D v), Lp.coeFn_sub (translateLp hf.continuous hc (x + v))
        (translateLp hf.continuous hc x), translateLp_ae_eval hf.continuous hc (x + v),
        translateLp_ae_eval hf.continuous hc x, hd, indicatorConstLp_coeFn (hs := hs) (hμs := hsf) (c := (1 : ℝ)) (p := 2)] with
      z h₁ h₂ h₃ h₄ h₅ h₆
    change ‖(translateLp hf.continuous hc (x + v) - translateLp hf.continuous hc x - D v) z‖ ≤
      (↑A * ‖v‖ ^ 2) * ‖I z‖
    rw [show _ = _ from h₁, Pi.sub_apply, show _ = _ from h₂, Pi.sub_apply, h₃, h₄, h₅,
      show I z = _ from h₆]
    by_cases hz : z ∈ s
    · simp only [indicator_of_mem hz, norm_one, mul_one]
      rw [show x + v - z = (x - z) + v by abel]
      exact taylor_bound_of_lipschitz_fderiv (hf.differentiable (by norm_num)) hA (x - z) v
    · obtain ⟨hxz, hxvz⟩ := hout z hz
      simp only [image_eq_zero_of_notMem_tsupport hxz, image_eq_zero_of_notMem_tsupport hxvz,
        fderiv_of_notMem_tsupport ℝ hxz, zero_apply, sub_zero, norm_zero,
        indicator_of_notMem hz, mul_zero, le_refl]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε ((A : ℝ) * ‖I‖)
  filter_upwards [ball_mem_nhds (0 : Spatial d) (lt_min zero_lt_one hδ)] with v hv
  have hv' : ‖v‖ < min 1 δ := by simpa only [mem_ball, dist_zero_right] using hv
  change ‖translateLp hf.continuous hc (x + v) - translateLp hf.continuous hc x - D v‖ ≤ ε * ‖v‖
  refine (hsmall v (hv'.le.trans (min_le_left _ _))).trans ?_
  calc
    _ = (‖v‖ * ((A : ℝ) * ‖I‖)) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hv'.le.trans (min_le_right _ _)) (by positivity)).trans
        (by simpa only [mul_comm δ] using hδε.le)) (norm_nonneg _)

/-- Spatial differentiation under translation acts on the kernel inside the (L^2) class. -/
theorem fderiv_translateLp_ae {f : EuclideanSpace ℝ (Fin d) → V} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x v : EuclideanSpace ℝ (Fin d)) :
    ⇑(fderiv ℝ (translateLp hf.continuous hc) x v) =ᵐ[volume]
      fun z => fderiv ℝ f (x - z) v := by
  rw [(hasFDerivAt_translateLp hf hc x).fderiv]
  exact translateDerivative_ae_eval _ _ _ _

/-- A compactly supported smooth kernel has a smooth translation map into (L^2). -/
theorem contDiff_translateLp {f : EuclideanSpace ℝ (Fin d) → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (translateLp hf.continuous hc) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_translateLp (hf.of_le (by simp)) hc x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
    refine ⟨fun x => (hasFDerivAt_translateLp hf2 hc x).differentiableAt, by simp, fun v => ?_⟩
    have hfv : ContDiff ℝ ∞ (fun w => fderiv ℝ f w v) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have heq : (fun x => fderiv ℝ (translateLp hf.continuous hc) x v) =
        translateLp hfv.continuous (hc.fderiv_apply ℝ v) :=
      funext fun x => Lp.ext ((fderiv_translateLp_ae hf2 hc x v).trans
        (translateLp_ae_eval (f := fun z => fderiv ℝ f z v) _ _ x).symm)
    rw [heq]
    exact ih hfv (hc.fderiv_apply ℝ v)

end MatrixChaos.Fields.Smooth
