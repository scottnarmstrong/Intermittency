module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Separable.Smooth.Version.DerivativeNorm
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded

/-! Spatial derivatives of a time integral of a smooth rescaled kernel. The time interval is
compact, so local bounds suffice to pass the derivatives under the integral. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace MatrixChaos

variable {d : ℕ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compKernel_hasFDerivAt_interval {a b : ℝ} {c s : ℝ → ℝ}
    (hc : Continuous c) (hs : Continuous s) {g : Space d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x z : Space d) :
    HasFDerivAt (fun y => ∫ r in a..b, c r * g (s r • (y + z)))
      (∫ r in a..b, (c r * s r) • fderiv ℝ g (s r • (x + z))) x := by
  let F (y : Space d) (r : ℝ) := c r * g (s r • (y + z))
  let D (y : Space d) (r : ℝ) := (c r * s r) • fderiv ℝ g (s r • (y + z))
  have hF (y : Space d) : Continuous (F y) :=
    hc.mul (hg.continuous.comp (hs.smul continuous_const))
  have hDc : Continuous (fun p : Space d × ℝ => D p.1 p.2) :=
    ((hc.comp continuous_snd).mul (hs.comp continuous_snd)).smul
      ((hg.continuous_fderiv (by simp)).comp
        ((hs.comp continuous_snd).smul (continuous_fst.add continuous_const)))
  have hD (y : Space d) : Continuous (D y) :=
    hDc.comp (continuous_const.prodMk continuous_id)
  have hK := (isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (s := Metric.ball x 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds _ zero_lt_one) (.of_forall fun y => (hF y).aestronglyMeasurable)
    ((hF x).intervalIntegrable _ _) (hD x).aestronglyMeasurable
    (.of_forall fun r hr y hy => hB (y, r) ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc hr⟩)
    (continuous_const.intervalIntegrable _ _) (.of_forall fun r _ y _ => ?_)
  have h₀ : HasFDerivAt (fun y : Space d => y + z) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).add_const z
  have h₁ := ((hg.differentiable (by simp) _).hasFDerivAt.comp y (h₀.const_smul (s r))).const_smul (c r)
  convert h₁ using 1
  · rfl
  · ext v
    simp only [D, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, mul_smul, Pi.smul_apply]

private theorem compKernel_fderiv_interval {a b : ℝ} {c s : ℝ → ℝ}
    (hc : Continuous c) (hs : Continuous s) {g : Space d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x z v : Space d) :
    fderiv ℝ (fun y => ∫ r in a..b, c r * g (s r • (y + z))) x v =
      ∫ r in a..b, (c r * s r) * fderiv ℝ g (s r • (x + z)) v := by
  rw [(compKernel_hasFDerivAt_interval hc hs hg x z).fderiv, ContinuousLinearMap.intervalIntegral_apply]
  · simp only [smul_apply, smul_eq_mul]
  · exact ((hc.mul hs).smul ((hg.continuous_fderiv (by simp)).comp
      (hs.smul continuous_const))).intervalIntegrable _ _

private theorem compKernel_contDiff_interval {a b : ℝ} {c s : ℝ → ℝ}
    (hc : Continuous c) (hs : Continuous s) {g : Space d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (z : Space d) : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∫ r in a..b, c r * g (s r • (y + z))) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing c g with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (compKernel_hasFDerivAt_interval hc hs hg x z).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (compKernel_hasFDerivAt_interval hc hs hg x z).differentiableAt,
      by simp, fun v => ?_⟩
    simp_rw [compKernel_fderiv_interval hc hs hg _ z v]
    exact ih (c := fun r => c r * s r) (g := fun y => fderiv ℝ g y v) (hc.mul hs)
      ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)

/-- The spatial derivative of a rescaled kernel integral is obtained by differentiating
the kernel and multiplying by one spatial rescaling factor per derivative. -/
theorem compKernel_iteratedFDeriv_interval {a b : ℝ} {c s : ℝ → ℝ}
    (hc : Continuous c) (hs : Continuous s) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) (x z : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun y => ∫ r in a..b, c r * g (s r • (y + z))) x v =
      ∫ r in a..b, c r * (s r) ^ n * iteratedFDeriv ℝ n g (s r • (x + z)) v := by
  induction n generalizing c g with
  | zero => simp only [iteratedFDeriv_zero_apply, pow_zero, mul_one]
  | succ n ih =>
    rw [Smooth.iteratedFDeriv_spatial_succ (compKernel_contDiff_interval hc hs hg z)]
    simp_rw [compKernel_fderiv_interval hc hs hg _ z (v (Fin.last n))]
    rw [ih (c := fun r => c r * s r) (g := fun y => fderiv ℝ g y (v (Fin.last n)))
      (hc.mul hs) ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)]
    simp only [Smooth.iteratedFDeriv_spatial_succ hg, pow_succ', mul_assoc]

end MatrixChaos
