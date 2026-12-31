module

public import AnomalousScaling.Common.SubGaussian.Moments
public import AnomalousScaling.Common.SubGaussian.Hoeffding
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sub-Gaussian variables

AZ, Lemma 5.8 (`l.pre.subgauss`): the exponential moments and the maximum (clause (c)), and the
whole lemma with one absolute constant. Also the passage from the Gaussian tail of AZ,
Assumption 1.1(iii), to a bound on `‖X‖_{ψ₂}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

namespace AnomalousScaling.SubGaussian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

/-- AZ, Lemma 5.8(c), exponential moments: `E e^{t|X|} ≤ 2 e^{t² b² / 2}` if `‖X‖_{ψ₂} ≤ b`. -/
theorem lintegral_exp_mul_norm_le {X : Ω → E} {b : ℝ} (hb : 0 ≤ b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ‖X ω‖)) ∂μ
      ≤ ENNReal.ofReal (2 * Real.exp (t ^ 2 * b ^ 2 / 2)) := by
  have h0 : 2 * Real.exp (t ^ 2 * b ^ 2 / 2) = 2 * Real.exp (t ^ 2 * (b + 0) ^ 2 / 2) := by
    rw [add_zero]
  rw [h0]
  refine le_ofReal_of_forall_pos (f := fun ε => 2 * Real.exp (t ^ 2 * (b + ε) ^ 2 / 2))
    (by fun_prop) fun ε hε => ?_
  have hs : 0 < b + ε := add_pos_of_nonneg_of_pos hb hε
  have h2 := lintegral_exp_sq_le_two_of_lt (X := X) (μ := μ) (b := b + ε)
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).2 (by linarith)))
  generalize b + ε = s at hs h2 ⊢
  have hpt (ω : Ω) : Real.exp (t * ‖X ω‖) ≤
      Real.exp (t ^ 2 * s ^ 2 / 2) * Real.exp (‖X ω‖ ^ 2 / s ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (t * s - ‖X ω‖ / s) ^ 2 / 2 := by positivity
    have h3 : (t * s - ‖X ω‖ / s) ^ 2 / 2
        = t ^ 2 * s ^ 2 / 2 + ‖X ω‖ ^ 2 / s ^ 2 / 2 - t * ‖X ω‖ := by
      field_simp
      ring
    have h4 : 0 ≤ ‖X ω‖ ^ 2 / s ^ 2 := by positivity
    linarith
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t ^ 2 * s ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal (Real.exp (t ^ 2 * s ^ 2 / 2)) * 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]

/-- AZ, Lemma 5.8(c), the maximum of finitely many variables (no independence). -/
theorem psi2Norm_sup'_norm_le [IsProbabilityMeasure μ] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {X : ι → Ω → E} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    psi2Norm (fun ω => s.sup' hs fun i => ‖X i ω‖) μ
      ≤ ENNReal.ofReal (2 * √(1 + Real.log s.card)) * s.sup fun i => psi2Norm (X i) μ := by
  have hN : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hlogN : 0 ≤ Real.log s.card := Real.log_nonneg hN
  have hC : 0 < 2 * √(1 + Real.log s.card) :=
    mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (2 * s.card) = Real.log 2 + Real.log s.card :=
    Real.log_mul two_ne_zero (by positivity)
  -- `L = log₂ (2N)`
  set L := Real.log (2 * s.card) / Real.log 2 with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hlog2, hlog]; linarith
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLC : √L ≤ 2 * √(1 + Real.log s.card) := by
    refine Real.sqrt_le_iff.2 ⟨hC.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith), hL, div_le_iff₀ hlog2, hlog]
    have : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hLC) _)
  refine le_ofReal_mul_of_forall_gt (Real.sqrt_pos.2 hL0) fun b hb hMb => ?_
  refine psi2Norm_le_of_lintegral_le (mul_pos (Real.sqrt_pos.2 hL0) hb) ?_
  set g := fun i ω => ENNReal.ofReal (Real.exp (‖X i ω‖ ^ 2 / b ^ 2)) with hg
  have hgm : ∀ i ∈ s, AEMeasurable (g i) μ := fun i hi => by
    have := (hX i hi).norm.aemeasurable
    fun_prop
  have hsum : ∫⁻ ω, ∑ i ∈ s, g i ω ∂μ ≤ ENNReal.ofReal (2 * s.card) := by
    rw [lintegral_finsetSum' s hgm]
    refine (Finset.sum_le_card_nsmul s _ 2 fun i hi => ?_).trans_eq ?_
    · exact lintegral_exp_sq_le_two_of_lt
        ((Finset.le_sup (f := fun i => psi2Norm (X i) μ) hi).trans_lt hMb)
    · rw [nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast]
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp
        (‖s.sup' hs fun i => ‖X i ω‖‖ ^ 2 / (√L * b) ^ 2))
      ≤ (∑ i ∈ s, g i ω) ^ L⁻¹ := by
    obtain ⟨i, hi, he⟩ := s.exists_mem_eq_sup' hs fun i => ‖X i ω‖
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f := fun i => g i ω) (fun _ _ => zero_le) hi)
      (inv_nonneg.2 hL0.le))
    rw [he, norm_norm, hg, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      mul_pow, Real.sq_sqrt hL0.le]
    congr 2
    field_simp
  have hjensen : ∫⁻ ω, (∑ i ∈ s, g i ω) ^ L⁻¹ ∂μ
      ≤ (∫⁻ ω, ∑ i ∈ s, g i ω ∂μ) ^ L⁻¹ := by
    have h1 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun ω => ∑ i ∈ s, g i ω)
      (inv_pos.2 hL0) (inv_le_one_of_one_le₀ hL1) μ
      (Finset.aemeasurable_fun_sum s hgm).aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ENNReal.rpow_one, div_one,
      one_div, inv_inv] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hL0.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hL0.ne', ENNReal.rpow_one] at h2
  refine (lintegral_mono hpt).trans (hjensen.trans ?_)
  refine (ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hL0.le)).trans_eq ?_
  have h2N : (0 : ℝ) < 2 * s.card := by positivity
  have hlog2N : Real.log (2 * s.card) ≠ 0 := by rw [hlog]; positivity
  rw [ENNReal.ofReal_rpow_of_pos h2N, Real.rpow_def_of_pos h2N, hL, inv_div,
    mul_div_cancel₀ _ hlog2N, Real.exp_log two_pos, ENNReal.ofReal_ofNat]

/-- A Gaussian tail `P[|X| > t] ≤ e^{-t²}` for `t ≥ 1` gives `‖X‖_{ψ₂} ≤ 2`. -/
theorem psi2Norm_le_two_of_gaussian_tail [IsProbabilityMeasure μ] {X : Ω → E}
    (hX : AEStronglyMeasurable X μ)
    (h : ∀ t : ℝ, 1 ≤ t → μ {ω | t < ‖X ω‖} ≤ ENNReal.ofReal (Real.exp (-t ^ 2))) :
    psi2Norm X μ ≤ 2 := by
  have hV : AEMeasurable (fun ω => ‖X ω‖ ^ 2) μ := hX.norm.aemeasurable.pow_const 2
  have htail (v : ℝ) (hv : 0 < v) :
      μ {ω | v < ‖X ω‖ ^ 2} ≤ ENNReal.ofReal (Real.exp (1 - v)) := by
    rcases le_or_gt 1 v with h1 | h1
    · have hsub : {ω | v < ‖X ω‖ ^ 2} ⊆ {ω | √v < ‖X ω‖} := fun ω hω =>
        (Real.sqrt_lt' (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
          (by simpa using hv.trans hω))).2 hω
      refine (measure_mono hsub).trans ((h _ (Real.one_le_sqrt.2 h1)).trans ?_)
      rw [Real.sq_sqrt hv.le]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  have hw (v : ℝ) : ∫ x in (0 : ℝ)..v, 4⁻¹ * Real.exp (x / 4) = Real.exp (v / 4) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (x / 4))
      (fun x _ => by simpa [mul_comm] using ((hasDerivAt_id x).div_const 4).exp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hexcess : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / 4) - 1) ∂μ ≤ 1 := by
    have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
      (g := fun x => 4⁻¹ * Real.exp (x / 4)) (.of_forall fun ω => sq_nonneg ‖X ω‖) hV
      (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)
      (.of_forall fun x => by positivity)
    simp only [hw] at hlayer
    rw [hlayer]
    have hneg : (-(3 / 4) : ℝ) < 0 := by norm_num
    have hi := (integrableOn_exp_mul_Ioi hneg 0).const_mul (Real.exp 1 / 4)
    calc _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp 1 / 4 * Real.exp (-(3 / 4) * x)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          refine (mul_le_mul_left (htail x hx) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          have e : Real.exp (1 - x) * Real.exp (x / 4)
              = Real.exp 1 * Real.exp (-(3 / 4) * x) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
          linear_combination (4⁻¹ : ℝ) * e
      _ = ENNReal.ofReal (Real.exp 1 / 3) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity),
            integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero]
          congr 1
          ring
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_lt_three])
  rw [← ENNReal.ofReal_ofNat 2]
  refine psi2Norm_le_of_lintegral_le two_pos ?_
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / 4) - 1) + 1 ∂μ := by
        refine lintegral_congr fun ω => ?_
        have : 1 ≤ Real.exp (‖X ω‖ ^ 2 / 4) := Real.one_le_exp (by positivity)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one,
          sub_add_cancel]
        norm_num
    _ ≤ 1 + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
        gcongr
    _ = 2 := one_add_one_eq_two

end AnomalousScaling.SubGaussian
