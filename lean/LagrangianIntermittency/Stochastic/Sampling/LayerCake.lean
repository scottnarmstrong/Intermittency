module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The layer-cake (Garsia–Neveu) inequality

If `E[(A - ε)₊] ≤ 4 E[S² 1_{ε ≤ A}]` for every level `ε`, then `E[A^q] ≤ (4q)^q E[S^{2q}]` for
every `q ≥ 1` (`ljstop_lintegral_rpow_le`).  One integrates the hypothesis, applied to the
truncations `A ∧ n`, against `q (q - 1) ε^{q-2} dε`, uses Hölder's inequality and lets `n → ∞`.
The measure must be finite: this is what makes `E[(A ∧ n)^q]` finite.

Source: the end of Step 5 of the proof of Proposition 4.4(d) (07:59).
-/

public section

namespace LagrangianIntermittency.Stochastic

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `∫₀^b (q - 1) ε^{q-2} dε = b^{q-1}` and `∫₀^b q (q - 1) ε^{q-2} (b - ε) dε = b^q`, in the
form of lower integrals over `(0, ∞)`. -/
private lemma ljstop_lintegral_weights {q : ℝ} (hq : 1 < q) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
        (ENNReal.ofReal b - ENNReal.ofReal t)) = ENNReal.ofReal b ^ q ∧
    (∫⁻ t in Ioi 0, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
        (Iic (ENNReal.ofReal b)).indicator 1 (ENNReal.ofReal t)) =
      ENNReal.ofReal q * ENNReal.ofReal b ^ (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hr : -1 < q - 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (q - 2)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have hint' : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hI : ∫ t in Ioc 0 b, t ^ (q - 2) = b ^ (q - 1) / (q - 1) := by
    rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hr),
      show q - 2 + 1 = q - 1 by ring, Real.zero_rpow hq1.ne', sub_zero]
  have hI' : ∫ t in Ioc 0 b, t ^ (q - 1) = b ^ q / q := by
    rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl (by linarith)),
      show q - 1 + 1 = q by ring, Real.zero_rpow hq0.ne', sub_zero]
  have hnn : ∀ t ∈ Ioc 0 b, 0 ≤ q * (q - 1) * t ^ (q - 2) := fun t ht ↦
    mul_nonneg (mul_nonneg hq0.le hq1.le) (Real.rpow_nonneg ht.1.le _)
  -- both integrands live on `(0, b]`
  have hres : ∀ f : ℝ → ℝ≥0∞, (∀ t, b < t → f t = 0) →
      ∫⁻ t in Ioi 0, f t = ∫⁻ t in Ioc 0 b, f t := fun f hf ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi hb, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      setLIntegral_eq_zero measurableSet_Ioi (fun t ht ↦ hf t ht), add_zero]
  constructor
  · rw [hres _ fun t ht ↦ by
        rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal ht.le), mul_zero],
      ENNReal.ofReal_rpow_of_nonneg hb hq0.le]
    have hf : IntegrableOn (fun t ↦ q * (q - 1) * t ^ (q - 2) * (b - t)) (Ioc 0 b) := by
      exact IntegrableOn.mul_continuousOn_of_subset (g' := fun t ↦ b - t) (K := Icc 0 b)
        (hint.const_mul (q * (q - 1))) (by fun_prop) measurableSet_Ioc isCompact_Icc
        Ioc_subset_Icc_self
    calc ∫⁻ t in Ioc 0 b, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
          (ENNReal.ofReal b - ENNReal.ofReal t)
        = ∫⁻ t in Ioc 0 b, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2) * (b - t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [ENNReal.ofReal_mul (hnn t ht), ENNReal.ofReal_sub _ ht.1.le]
      _ = ENNReal.ofReal (∫ t in Ioc 0 b, q * (q - 1) * t ^ (q - 2) * (b - t)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hf ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (hnn t ht) (sub_nonneg.2 ht.2)
      _ = ENNReal.ofReal (b ^ q) := by
          congr 1
          have : ∫ t in Ioc 0 b, q * (q - 1) * t ^ (q - 2) * (b - t) =
              ∫ t in Ioc 0 b, q * (q - 1) * b * t ^ (q - 2) - q * (q - 1) * t ^ (q - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            have : t ^ (q - 1) = t ^ (q - 2) * t := by
              rw [← Real.rpow_add_one ht.1.ne']
              ring_nf
            simp only [this]
            ring
          have hbq : b ^ q = b ^ (q - 1) * b := by
            rw [← Real.rpow_add_one' hb (by linarith : q - 1 + 1 ≠ 0), sub_add_cancel]
          rw [this, integral_sub (hint.const_mul _) (hint'.const_mul _), integral_const_mul,
            integral_const_mul, hI, hI', hbq]
          field_simp
          ring
  · rw [hres _ fun t ht ↦ by
        rw [indicator_of_notMem, mul_zero]
        exact fun h ↦ absurd ((ENNReal.ofReal_le_ofReal_iff hb).1 h) (not_le.2 ht),
      ENNReal.ofReal_rpow_of_nonneg hb hq1.le, ← ENNReal.ofReal_mul hq0.le]
    calc ∫⁻ t in Ioc 0 b, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
          (Iic (ENNReal.ofReal b)).indicator 1 (ENNReal.ofReal t)
        = ∫⁻ t in Ioc 0 b, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [indicator_of_mem (mem_Iic.2 (ENNReal.ofReal_le_ofReal ht.2)), Pi.one_apply,
            mul_one]
      _ = ENNReal.ofReal (∫ t in Ioc 0 b, q * (q - 1) * t ^ (q - 2)) := by
          refine (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hnn t ht
      _ = ENNReal.ofReal (q * b ^ (q - 1)) := by
          rw [integral_const_mul, hI]
          field_simp

/-- The layer-cake inequality for a bounded variable `B`, for exponents `q > 1`. -/
private lemma ljstop_lintegral_rpow_le_of_bounded [IsFiniteMeasure μ] {B S : Ω → ℝ≥0∞}
    (hB : Measurable B) (hS : Measurable S) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hBM : ∀ ω, B ω ≤ M)
    (hlayer : ∀ ε : ℝ≥0∞, ∫⁻ ω, (B ω - ε) ∂μ ≤
      4 * ∫⁻ ω, {ω | ε ≤ B ω}.indicator (fun ω ↦ S ω ^ 2) ω ∂μ)
    {q : ℝ} (hq : 1 < q) :
    ∫⁻ ω, B ω ^ q ∂μ ≤ ENNReal.ofReal ((4 * q) ^ q) * ∫⁻ ω, S ω ^ (2 * q) ∂μ := by
  have hq0 : 0 < q := by linarith
  have hBtop : ∀ ω, B ω ≠ ⊤ := fun ω ↦ ne_top_of_le_ne_top hM (hBM ω)
  have hw : Measurable fun t : ℝ ↦ ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) := by fun_prop
  -- integrate the hypothesis against the weight and exchange the integrals
  have hleft : ∫⁻ ω, B ω ^ q ∂μ = ∫⁻ t in Ioi 0,
      ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) * ∫⁻ ω, (B ω - ENNReal.ofReal t) ∂μ := by
    have h1 : ∀ ω, B ω ^ q = ∫⁻ t in Ioi 0,
        ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) * (B ω - ENNReal.ofReal t) := fun ω ↦ by
      have h := (ljstop_lintegral_weights hq (ENNReal.toReal_nonneg (a := B ω))).1
      rw [ENNReal.ofReal_toReal (hBtop ω)] at h
      exact h.symm
    simp_rw [h1]
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_congr fun t ↦ lintegral_const_mul _ (by fun_prop)
  have hind : Measurable fun p : Ω × ℝ ↦
      {ω | ENNReal.ofReal p.2 ≤ B ω}.indicator (fun ω ↦ S ω ^ 2) p.1 := by
    have hset : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 ≤ B p.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact (show Measurable fun p : Ω × ℝ ↦ S p.1 ^ 2 by fun_prop).indicator hset
  have hright : ∫⁻ t in Ioi 0, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
        ∫⁻ ω, {ω | ENNReal.ofReal t ≤ B ω}.indicator (fun ω ↦ S ω ^ 2) ω ∂μ =
      ENNReal.ofReal q * ∫⁻ ω, S ω ^ 2 * B ω ^ (q - 1) ∂μ := by
    have h1 : ∀ ω, ENNReal.ofReal q * (S ω ^ 2 * B ω ^ (q - 1)) = ∫⁻ t in Ioi 0,
        ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
          {ω | ENNReal.ofReal t ≤ B ω}.indicator (fun ω ↦ S ω ^ 2) ω := fun ω ↦ by
      have h := (ljstop_lintegral_weights hq (ENNReal.toReal_nonneg (a := B ω))).2
      rw [ENNReal.ofReal_toReal (hBtop ω)] at h
      have h' : ∀ t : ℝ, ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
            {ω | ENNReal.ofReal t ≤ B ω}.indicator (fun ω ↦ S ω ^ 2) ω =
          S ω ^ 2 * (ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
            (Iic (B ω)).indicator 1 (ENNReal.ofReal t)) := fun t ↦ by
        by_cases ht : ENNReal.ofReal t ≤ B ω
        · simp [ht, mul_comm]
        · simp [ht]
      simp_rw [h']
      have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (q * (q - 1) * t ^ (q - 2)) *
          (Iic (B ω)).indicator 1 (ENNReal.ofReal t) :=
        hw.mul ((measurable_one.indicator measurableSet_Iic).comp ENNReal.measurable_ofReal)
      rw [lintegral_const_mul _ hmeas, h]
      ring
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun ω ↦ S ω ^ 2 * B ω ^ (q - 1))]
    simp_rw [h1]
    rw [lintegral_lintegral_swap ((hw.comp measurable_snd).mul hind).aemeasurable]
    exact lintegral_congr fun t ↦
      (lintegral_const_mul _ (hind.comp measurable_prodMk_right)).symm
  have hkey : ∫⁻ ω, B ω ^ q ∂μ ≤
      4 * ENNReal.ofReal q * ∫⁻ ω, S ω ^ 2 * B ω ^ (q - 1) ∂μ := by
    rw [hleft, mul_assoc, ← hright, ← lintegral_const_mul' 4 _ (by norm_num)]
    refine lintegral_mono fun t ↦ ?_
    simp only [mul_left_comm (4 : ℝ≥0∞)]
    exact mul_le_mul_right (hlayer _) _
  -- Hölder's inequality and absorption
  set I := ∫⁻ ω, B ω ^ q ∂μ with hI
  set J := ∫⁻ ω, S ω ^ (2 * q) ∂μ with hJ
  have hItop : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, M ^ q ∂μ) ?_
      (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hBM ω) hq0.le)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le hM) (measure_ne_top _ _)
  have hpq := Real.HolderConjugate.conjExponent hq
  have hHolder : ∫⁻ ω, S ω ^ 2 * B ω ^ (q - 1) ∂μ ≤ J ^ (1 / q) * I ^ (1 - 1 / q) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω ↦ S ω ^ 2)
      (g := fun ω ↦ B ω ^ (q - 1)) (by fun_prop) (by fun_prop)
    have h2 : ∀ ω, (S ω ^ 2) ^ q = S ω ^ (2 * q) := fun ω ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
    have h3 : ∀ ω, (B ω ^ (q - 1)) ^ q.conjExponent = B ω ^ q := fun ω ↦ by
      rw [← ENNReal.rpow_mul, Real.conjExponent, mul_div_cancel₀ _ (by linarith : q - 1 ≠ 0)]
    have h4 : 1 / q.conjExponent = 1 - 1 / q := by
      rw [Real.conjExponent, one_div_div, sub_div, div_self hq0.ne']
    simp only [Pi.mul_apply, h2, h3, h4] at h
    exact h
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]
    exact zero_le
  have hsplit : I = I ^ (1 / q) * I ^ (1 - 1 / q) := by
    rw [← ENNReal.rpow_add _ _ h0 hItop, add_sub_cancel, ENNReal.rpow_one]
  have hroot : I ^ (1 / q) ≤ 4 * ENNReal.ofReal q * J ^ (1 / q) := by
    have hpow0 : I ^ (1 - 1 / q) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, h0, hItop]
    have hpowtop : I ^ (1 - 1 / q) ≠ ⊤ := by
      simp [ENNReal.rpow_eq_top_iff, h0, hItop]
    rw [← ENNReal.mul_le_mul_iff_left hpow0 hpowtop, ← hsplit, mul_assoc]
    exact hkey.trans (mul_le_mul_right hHolder _)
  have h := ENNReal.rpow_le_rpow hroot hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at h

/-- **The layer-cake inequality**: if `∫ (A - ε)₊ ≤ 4 ∫_{ε ≤ A} S²` for every level `ε`, then
`∫ A^q ≤ (4q)^q ∫ S^{2q}` for every `q ≥ 1`, on a finite measure space. -/
theorem ljstop_lintegral_rpow_le [IsFiniteMeasure μ] {A S : Ω → ℝ≥0∞}
    (hA : AEMeasurable A μ) (hS : AEMeasurable S μ)
    (hlayer : ∀ ε : ℝ≥0∞, ∫⁻ ω, (A ω - ε) ∂μ ≤
      4 * ∫⁻ ω, {ω | ε ≤ A ω}.indicator (fun ω ↦ S ω ^ 2) ω ∂μ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ ω, A ω ^ q ∂μ ≤ ENNReal.ofReal ((4 * q) ^ q) * ∫⁻ ω, S ω ^ (2 * q) ∂μ := by
  rcases hq.eq_or_lt with rfl | hq
  · have h := hlayer 0
    simpa [ENNReal.rpow_two] using h
  have hq0 : 0 < q := by linarith
  -- pass to measurable versions
  obtain ⟨A', hA'm, hAA'⟩ := hA
  obtain ⟨S', hS'm, hSS'⟩ := hS
  have hlayer' : ∀ ε : ℝ≥0∞, ∫⁻ ω, (A' ω - ε) ∂μ ≤
      4 * ∫⁻ ω, {ω | ε ≤ A' ω}.indicator (fun ω ↦ S' ω ^ 2) ω ∂μ := fun ε ↦ by
    have h1 : ∫⁻ ω, (A ω - ε) ∂μ = ∫⁻ ω, (A' ω - ε) ∂μ :=
      lintegral_congr_ae (hAA'.mono fun ω h ↦ by simp only [h])
    have h2 : ∫⁻ ω, {ω | ε ≤ A ω}.indicator (fun ω ↦ S ω ^ 2) ω ∂μ =
        ∫⁻ ω, {ω | ε ≤ A' ω}.indicator (fun ω ↦ S' ω ^ 2) ω ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hAA', hSS'] with ω h h'
      simp only [indicator_apply, mem_ofPred_eq, h, h']
    rw [← h1, ← h2]
    exact hlayer ε
  rw [lintegral_congr_ae (hAA'.mono fun ω h ↦ by simp only [h] :
      (fun ω ↦ A ω ^ q) =ᵐ[μ] fun ω ↦ A' ω ^ q),
    lintegral_congr_ae (hSS'.mono fun ω h ↦ by simp only [h] :
      (fun ω ↦ S ω ^ (2 * q)) =ᵐ[μ] fun ω ↦ S' ω ^ (2 * q))]
  -- truncate
  have hsup : ∀ ω, A' ω ^ q = ⨆ n : ℕ, min (A' ω) n ^ q := fun ω ↦ by
    have h : ⨆ n : ℕ, min (A' ω) n = A' ω := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    conv_lhs => rw [← h]
    exact (ENNReal.orderIsoRpow q hq0).map_iSup _
  simp_rw [hsup]
  rw [lintegral_iSup (f := fun (n : ℕ) ω ↦ min (A' ω) n ^ q) (fun n ↦ by fun_prop)
    fun i j hij ω ↦ ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.2 hij)) hq0.le]
  refine iSup_le fun n ↦ ljstop_lintegral_rpow_le_of_bounded (M := n) (by fun_prop) hS'm
    (ENNReal.natCast_ne_top n) (fun ω ↦ min_le_right _ _) (fun ε ↦ ?_) hq
  rcases le_or_gt ε n with hε | hε
  · have hset : {ω | ε ≤ min (A' ω) n} = {ω | ε ≤ A' ω} := by
      ext ω
      simp [hε]
    rw [hset]
    exact (lintegral_mono fun ω ↦ tsub_le_tsub_right (min_le_left _ _) _).trans (hlayer' ε)
  · have h0 : ∀ ω, min (A' ω) n - ε = 0 := fun ω ↦
      tsub_eq_zero_of_le ((min_le_right _ _).trans hε.le)
    simp [h0]

end LagrangianIntermittency.Stochastic
