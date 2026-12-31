module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Jacobian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Finite differences of Euler compositions

The two-point Jacobian moment bound gives a quadratic Taylor remainder in each finite
`L^q`. This replaces the derivative refinement recursion when transferring convergence
from positions to Jacobians.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ}

private theorem flowJacobian_measurable_euler (h : IsFlowDriver P 𝓕 s₀ Λ V) (π : List ℝ≥0) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π p.1 p.2) :=
  measurable_flowEuler (fun u ω => (h.smooth u ω).continuous)
    (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))

/-- The Euler Jacobian is jointly measurable in the sample and the initial condition. -/
theorem IsFlowDriver.measurable_fderiv_flowEuler (h : IsFlowDriver P 𝓕 s₀ Λ V) (π : List ℝ≥0) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (flowEuler V b π p.1) p.2) := by
  have hm := flowJacobian_measurable_euler (b := b) h π
  exact (measurable_fderiv_comp (Ω := Ω × EuclideanSpace ℝ (Fin d))
    (f := fun p => flowEuler V b π p.1)
    (fun p => contDiff_flowEuler (fun u ω => (h.smooth u ω).of_le (by norm_num)) π p.1)
    (fun z => (hm.comp (measurable_fst.prodMk measurable_const) :
      Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π p.1 z)).stronglyMeasurable)
    measurable_snd).measurable

private theorem flowJacobian_remainder_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ 1 f) (x v : E) :
    f (x + v) - f x - fderiv ℝ f x v =
      ∫ r in (0 : ℝ)..1, (fderiv ℝ f (x + r • v) - fderiv ℝ f x) v := by
  have hc : Continuous (fun r : ℝ => fderiv ℝ f (x + r • v) v) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul
      continuous_const))).clm_apply continuous_const
  have hline (r : ℝ) : HasDerivAt (fun a : ℝ => x + a • v) v r := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add x
  have hd (r : ℝ) : HasDerivAt (fun a : ℝ => f (x + a • v))
      (fderiv ℝ f (x + r • v) v) r :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r (hline r)
  simp only [sub_apply]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  simp

private theorem flowJacobian_norm_integral_pow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Continuous f) (q : ℕ) :
    ‖∫ r in (0 : ℝ)..1, f r‖ ^ q ≤ ∫ r in (0 : ℝ)..1, ‖f r‖ ^ q := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) q).map_integral_le (continuous_pow q).continuousOn
    isClosed_Ici (ae_of_all _ fun r => norm_nonneg (f r))
    (hf.norm.intervalIntegrable 0 1).1 ((hf.norm.pow q).intervalIntegrable 0 1).1

private theorem flowJacobian_remainder_moment
    {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ∀ ω, ContDiff ℝ 1 (F ω))
    (hm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (F p.1) p.2))
    {q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y, Integrable (fun ω => ‖fderiv ℝ (F ω) x - fderiv ℝ (F ω) y‖ ^ q) P ∧
      ∫ ω, ‖fderiv ℝ (F ω) x - fderiv ℝ (F ω) y‖ ^ q ∂P ≤ C * ‖x - y‖ ^ q)
    [IsFiniteMeasure P] (x v : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ ω, ENNReal.ofReal (‖F ω (x + v) - F ω x - fderiv ℝ (F ω) x v‖ ^ q) ∂P) ≤
      ENNReal.ofReal (C * ‖v‖ ^ q * ‖v‖ ^ q) := by
  let G (p : Ω × ℝ) := fderiv ℝ (F p.1) (x + p.2 • v) - fderiv ℝ (F p.1) x
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hG : Measurable G :=
    (hm.comp (measurable_fst.prodMk (measurable_const.add (measurable_snd.smul_const v)))).sub
      (hm.comp (measurable_fst.prodMk measurable_const))
  calc
    _ ≤ ∫⁻ ω, ∫⁻ r, ENNReal.ofReal (‖G (ω, r)‖ ^ q * ‖v‖ ^ q) ∂μ ∂P := by
      refine lintegral_mono fun ω => ?_
      have hc : Continuous (fun r : ℝ => G (ω, r)) := by
        change Continuous (fun r : ℝ => fderiv ℝ (F ω) (x + r • v) - fderiv ℝ (F ω) x)
        exact ((hf ω).continuous_fderiv one_ne_zero |>.comp
          (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
      rw [flowJacobian_remainder_eq_integral (hf ω)]
      refine (ENNReal.ofReal_le_ofReal (flowJacobian_norm_integral_pow_le
        (hc.clm_apply continuous_const) q)).trans ?_
      have hi : Continuous (fun r : ℝ => ‖G (ω, r) v‖ ^ q) :=
        (hc.clm_apply (continuous_const (y := v))).norm.pow q
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
        (hi.intervalIntegrable 0 1).1
        (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)]
      refine lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((G (ω, r)).le_opNorm v) q
    _ = ∫⁻ r, ∫⁻ ω, ENNReal.ofReal (‖G (ω, r)‖ ^ q * ‖v‖ ^ q) ∂P ∂μ := by
      have h := ((hG.norm.pow_const q).mul_const (‖v‖ ^ q)).ennreal_ofReal
      rw [← lintegral_prod _ h.aemeasurable, lintegral_prod_symm _ h.aemeasurable]
    _ ≤ _ := by
      calc
        _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C * ‖v‖ ^ q * ‖v‖ ^ q) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [self_mem_ae_restrict (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
            with r hr
          obtain ⟨hi, hle⟩ := hbound (x + r • v) x
          rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _) (ae_of_all _ fun _ => by positivity),
            integral_mul_const]
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_right (hle.trans ?_) (by positivity)
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr.1.le (norm_nonneg _))
            (mul_le_of_le_one_left (norm_nonneg _) hr.2) _) hC
        _ = _ := by simp

/-- Finite differences approximate the derivative with a quadratic Taylor remainder,
uniformly over the Euler partition and the initial condition. -/
theorem IsFlowDriver.exists_eLpNorm_flowEuler_remainder_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ x v : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => flowEuler V b π ω (x + v) - flowEuler V b π ω x -
        fderiv ℝ (flowEuler V b π ω) x v) q P ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨C, hC⟩ := h.exists_moment_fderiv_flowEuler_sub_le B hq
  have hq0 : q ≠ 0 := by omega
  have hr : 0 < (q : ℝ) := by positivity
  refine ⟨(max C 0) ^ (q : ℝ)⁻¹, Real.rpow_nonneg (le_max_right _ _) _,
    fun b hb π hπ hmem x v => ?_⟩
  have hm := flowJacobian_measurable_euler (b := b) h π
  have hJ := h.measurable_fderiv_flowEuler (b := b) π
  have hF (y : EuclideanSpace ℝ (Fin d)) : Measurable (fun ω => flowEuler V b π ω y) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hD : Measurable (fun ω => fderiv ℝ (flowEuler V b π ω) x v) :=
    ((ContinuousLinearMap.apply ℝ _ v).continuous.measurable).comp
      (hJ.comp (measurable_id.prodMk measurable_const))
  have hkey := flowJacobian_remainder_moment
    (fun ω => contDiff_flowEuler (fun u ω => (h.smooth u ω).of_le (by norm_num)) π ω)
    hJ (le_max_right C 0)
    (fun y z => let H := hC b hb π hπ hmem y z
      ⟨H.1, H.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) x v
  have hp : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hq0
  have hmR : AEStronglyMeasurable (fun ω => flowEuler V b π ω (x + v) -
      flowEuler V b π ω x - fderiv ℝ (flowEuler V b π ω) x v) P :=
    (((hF (x + v)).sub (hF x)).sub hD).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp (ENNReal.natCast_ne_top q)
    hmR, ENNReal.toReal_natCast, one_div]
  have en (z : EuclideanSpace ℝ (Fin d)) : ‖z‖ₑ ^ (q : ℝ) =
      ENNReal.ofReal (‖z‖ ^ q) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le,
      Real.rpow_natCast]
  simp only [en]
  refine (ENNReal.rpow_le_rpow hkey (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (mul_nonneg (le_max_right _ _) (by positivity)) (by positivity),
    Real.mul_rpow (le_max_right _ _) (by positivity),
    ← Real.rpow_natCast (‖v‖), ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne',
    Real.rpow_one, mul_assoc, pow_two]

end MatrixChaos
