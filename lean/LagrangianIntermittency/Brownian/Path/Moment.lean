module

public import SpontaneousStochasticity.Brown.Path
import SpontaneousStochasticity.Brown.StoppingGeometry
import LagrangianIntermittency.Brownian.Path.Law
import LagrangianIntermittency.Brownian.Path.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Moments of the running supremum and of the modulus of a Brownian path

*Lagrangian intermittency*, `sections/10-clt.tex:106`. The moments of `sup_{s ≤ t} |W_s|` come from
the tail bound by the layer cake formula; the expected modulus on a mesh then follows from the
fourth moment, the stationarity of the increments and Jensen's inequality (this replaces Doob's
inequality of the paper). -/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

/-- **Moments of the running supremum** of a centered Brownian path:
`𝔼 sup_{s ≤ t} ‖w s‖^p ≤ C(d,p) (σt)^{p/2}`. -/
theorem llbm_sup_moment (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (sigma : Set.Ioi (0 : ℝ)) (t : ℝ≥0),
      ∫⁻ w, ⨆ s : Set.Iic t, ‖w s‖ₑ ^ p ∂(brownianPathLaw sigma (0 : Vec d)).toMeasure ≤
        ENNReal.ofReal (C * (sigma.1 * (t : ℝ)) ^ (p / 2)) := by
  have hΓ : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
  set C : ℝ := d * p * 2 ^ p * Real.Gamma (p / 2) + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun sigma t => ?_⟩
  have hs : 0 < sigma.1 := sigma.2
  rcases eq_or_ne t 0 with rfl | ht0
  · have h0 : ∀ᵐ w ∂(brownianPathLaw sigma (0 : Vec d)).toMeasure,
        ⨆ s : Set.Iic (0 : ℝ≥0), ‖w s‖ₑ ^ p = 0 := by
      filter_upwards [brownianPathLaw_ae_start sigma (0 : Vec d)] with w hw
      refine ENNReal.iSup_eq_zero.2 fun s => ?_
      have h0s : (s : ℝ≥0) = 0 := le_bot_iff.1 s.2
      rw [h0s, hw, enorm_zero, ENNReal.zero_rpow_of_pos hp]
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact zero_le
  have ht : 0 < t := pos_iff_ne_zero.2 ht0
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have : Nonempty (Set.Iic t) := ⟨⟨t, le_rfl⟩⟩
  let M (w : ContinuousPath (Vec d)) : ℝ := ⨆ s : Set.Iic t, ‖w s‖
  have hbdd (w : ContinuousPath (Vec d)) : BddAbove (Set.range fun s : Set.Iic t => ‖w s‖) := by
    have hK : IsCompact (Set.Iic t) := by
      rw [← Set.Icc_bot]
      exact isCompact_Icc
    have h := hK.bddAbove_image (f := fun s => ‖w s‖) w.continuous.norm.continuousOn
    rwa [Set.image_eq_range] at h
  have hM0 (w) : 0 ≤ M w := Real.iSup_nonneg fun _ => norm_nonneg _
  have hMm : Measurable M :=
    (lowerSemicontinuous_ciSup (f := fun (s : Set.Iic t) (w : ContinuousPath (Vec d)) => ‖w s‖)
      hbdd fun s => (continuous_eval_const (F := ContinuousPath (Vec d)) (s : ℝ≥0)).norm
        |>.lowerSemicontinuous).measurable
  have hsup (w : ContinuousPath (Vec d)) :
      ⨆ s : Set.Iic t, ‖w s‖ₑ ^ p = ENNReal.ofReal (M w ^ p) := by
    have hK : IsCompact (Set.Iic t) := by
      rw [← Set.Icc_bot]
      exact isCompact_Icc
    obtain ⟨s₀, hs₀, hmax⟩ := hK.exists_isMaxOn ⟨t, le_rfl⟩ (f := fun s => ‖w s‖)
      w.continuous.norm.continuousOn
    have hMs : M w = ‖w s₀‖ :=
      le_antisymm (ciSup_le fun s => hmax s.2) (le_ciSup (hbdd w) ⟨s₀, hs₀⟩)
    rw [hMs, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
    refine le_antisymm (iSup_le fun s => ENNReal.rpow_le_rpow ?_ hp.le)
      (le_iSup (fun s : Set.Iic t => ‖w s‖ₑ ^ p) ⟨s₀, hs₀⟩)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmax s.2)
  simp_rw [hsup]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ hM0) hMm.aemeasurable hp]
  set b : ℝ := (4 * sigma.1 * t)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have htail : ∀ a ∈ Set.Ioi (0 : ℝ),
      (brownianPathLaw sigma (0 : Vec d)).toMeasure {w | a < M w} *
        ENNReal.ofReal (a ^ (p - 1)) ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal (a ^ (p - 1) * Real.exp (-b * a ^ (2 : ℝ))) := by
    intro a ha
    have h : (brownianPathLaw sigma (0 : Vec d)).toMeasure {w | a < M w} ≤
        (2 * d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-b * a ^ (2 : ℝ))) := by
      have he : -(a ^ 2 / (4 * sigma.1 * (t : ℝ))) = -b * a ^ (2 : ℝ) := by
        rw [Real.rpow_two, hb]
        ring
      rw [← he]
      refine (measure_mono fun w hw => ?_).trans (llbm_sup_tail sigma ha ht)
      obtain ⟨s, hsM⟩ := exists_lt_of_lt_ciSup (show a < ⨆ s : Set.Iic t, ‖w s‖ from hw)
      refine ⟨s, s.2, hsM.le.trans ((pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_)⟩
      · exact Real.iSup_nonneg fun _ => abs_nonneg _
      · rw [Real.norm_eq_abs]
        exact le_ciSup (f := fun i => |w s i|) (Set.finite_range _).bddAbove i
    refine (mul_le_mul_left h _).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _), mul_assoc, mul_comm
      (ENNReal.ofReal _)]
  have hint : IntegrableOn (fun a : ℝ => a ^ (p - 1) * Real.exp (-b * a ^ (2 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith only [hp]) (by norm_num) hb0
  have hval : ∫ a in Set.Ioi (0 : ℝ), a ^ (p - 1) * Real.exp (-b * a ^ (2 : ℝ)) =
      2 ^ p * (sigma.1 * t) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2) := by
    rw [integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith only [hp]) hb0,
      show p - 1 + 1 = p by ring]
    congr 2
    have h4 : (4 : ℝ) ^ (p / 2) = 2 ^ p := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      ring_nf
    rw [hb, show -p / 2 = -(p / 2) by ring, Real.inv_rpow (by positivity), Real.rpow_neg (by
      positivity), inv_inv, mul_assoc,
      Real.mul_rpow (by norm_num) (by positivity), h4]
  have hI : ∫⁻ a in Set.Ioi (0 : ℝ),
      (brownianPathLaw sigma (0 : Vec d)).toMeasure {w | a < M w} * ENNReal.ofReal (a ^ (p - 1)) ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal
        (2 ^ p * (sigma.1 * t) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2)) := by
    refine (setLIntegral_mono' measurableSet_Ioi htail).trans_eq ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top
      d)),
      ← ofReal_integral_eq_lintegral_ofReal hint, hval]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ha) _) (Real.exp_nonneg _)
  refine (mul_le_mul_right hI _).trans ?_
  rw [show (2 * d : ℝ≥0∞) = ENNReal.ofReal (2 * d) by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX : 0 ≤ (sigma.1 * t) ^ (p / 2) := by positivity
  calc _ = (C - 1) * (sigma.1 * t) ^ (p / 2) := by
        rw [hC]
        ring
    _ ≤ C * (sigma.1 * t) ^ (p / 2) := by
        exact mul_le_mul_of_nonneg_right (by linarith only) hX

/-- **Expected modulus on a mesh** (`sections/10-clt.tex:106`): with `δ = s / N`,
`𝔼 max_{i<N} sup_{r ≤ δ} ‖w (iδ + r) - w (iδ)‖ ≤ C(d) √(σs) N^{-1/4}`. -/
theorem llbm_modulus (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (sigma : Set.Ioi (0 : ℝ)) (s : ℝ≥0) (N : ℕ),
      ∫⁻ w, ⨆ i : Fin N, ⨆ r : Set.Iic (s / N),
          ‖w ((i : ℕ) * (s / N) + r) - w ((i : ℕ) * (s / N))‖ₑ
          ∂(brownianPathLaw sigma (0 : Vec d)).toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (sigma.1 * s) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C, hC, hmom⟩ := llbm_sup_moment d (p := 4) four_pos
  refine ⟨C ^ (1 / 4 : ℝ), by positivity, fun sigma s N => ?_⟩
  have hs : 0 < sigma.1 := sigma.2
  set μ := (brownianPathLaw sigma (0 : Vec d)).toMeasure with hμ
  set δ : ℝ≥0 := s / N with hδ
  let Y (i : Fin N) (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
    ⨆ r : Set.Iic δ, ‖w ((i : ℕ) * δ + r) - w ((i : ℕ) * δ)‖ₑ
  have hYm (i : Fin N) : Measurable (Y i) :=
    (lowerSemicontinuous_iSup fun r : Set.Iic δ =>
      ((continuous_eval_const (F := ContinuousPath (Vec d)) ((i : ℕ) * δ + r)).sub
        (continuous_eval_const (F := ContinuousPath (Vec d)) ((i : ℕ) * δ))).enorm
          |>.lowerSemicontinuous).measurable
  have h4 (i : Fin N) : ∫⁻ w, Y i w ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (C * (sigma.1 * (δ : ℝ)) ^ (2 : ℝ)) := by
    let T (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
      ⟨fun t => w ((i : ℕ) * δ + t) - w ((i : ℕ) * δ), by fun_prop⟩
    have hTm : Measurable T :=
      ContinuousMap.measurable_iff_eval.2 fun t =>
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    have hlaw : μ.map T = μ := llbm_increments sigma 0 ((i : ℕ) * δ) fun _ _ => rfl
    have hm : Measurable fun w : ContinuousPath (Vec d) => ⨆ r : Set.Iic δ, ‖w r‖ₑ ^ (4 : ℝ) :=
      (lowerSemicontinuous_iSup fun r : Set.Iic δ =>
        (ENNReal.continuous_rpow_const.comp
          (continuous_eval_const (F := ContinuousPath (Vec d)) (r : ℝ≥0)).enorm)
            |>.lowerSemicontinuous).measurable
    have h := hmom sigma δ
    rw [← hμ, show (4 : ℝ) / 2 = 2 by norm_num] at h
    rw [← hlaw, lintegral_map hm hTm] at h
    refine le_of_eq_of_le (lintegral_congr fun w => ?_) h
    exact (ENNReal.orderIsoRpow 4 four_pos).map_iSup _
  have hmax (w : ContinuousPath (Vec d)) : (⨆ i, Y i w) ^ (4 : ℝ) ≤ ∑ i, Y i w ^ (4 : ℝ) := by
    refine ((ENNReal.orderIsoRpow 4 four_pos).map_iSup fun i => Y i w).trans_le (iSup_le fun i =>
      ?_)
    exact Finset.single_le_sum (f := fun i => Y i w ^ (4 : ℝ)) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  have hjensen : ∫⁻ w, ⨆ i, Y i w ∂μ ≤ (∫⁻ w, (⨆ i, Y i w) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (p := 1) (q := 4)
      (f := fun w => ⨆ i, Y i w) (by norm_num)
    have hm := (Measurable.iSup hYm).aestronglyMeasurable (μ := μ)
    rw [eLpNorm_one_eq_lintegral_enorm hm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
      ENNReal.ofNat_ne_top hm] at h
    simpa only [enorm_eq_self, ENNReal.toReal_ofNat] using h
  have hsum : ∫⁻ w, (⨆ i, Y i w) ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (N * (C * (sigma.1 * (δ : ℝ)) ^ (2 : ℝ))) := by
    refine (lintegral_mono hmax).trans ?_
    rw [lintegral_finsetSum _ fun i _ => (hYm i).pow_const _,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hjensen.trans ((ENNReal.rpow_le_rpow hsum (by norm_num)).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.cast_zero, zero_mul, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      mul_zero]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hX : 0 ≤ sigma.1 * (s : ℝ) := mul_nonneg hs.le s.coe_nonneg
  have h : (N : ℝ) * (C * (sigma.1 * (δ : ℝ)) ^ (2 : ℝ)) =
      C * (sigma.1 * s) ^ (2 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
    rw [hδ, NNReal.coe_div, NNReal.coe_natCast, Real.rpow_two, Real.rpow_two, Real.rpow_neg_one]
    field_simp
  rw [h, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul hX, ← Real.rpow_mul hN0.le, Real.sqrt_eq_rpow]
  norm_num

end LagrangianIntermittency.Brownian
