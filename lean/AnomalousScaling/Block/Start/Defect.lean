module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Proof.Recurrence.Vector
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The first-scale defect in a real moment

A finite binomial majorant and Cauchy–Schwarz give the estimate in
sections/10-block.tex:205–220. Only the indicated finite range of defect
moments is used.
-/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace AnomalousScaling.Block

private theorem firstScales_binomial_term {p u : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    {K : ℕ} (hK : (K : ℝ) ≤ p) (i : ℕ) :
    (K.choose i : ℝ) * (u * Real.sqrt (2 * ((i : ℝ) + 1))) ^ (i + 1) ≤
      (2 * Real.exp 1 * u) * (4 * Real.exp 1 * p * u) ^ i := by
  have hpow (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hbase : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, hbase]
  let v : ℝ := (i : ℝ) + 1
  have hv : 1 ≤ v := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hroot : Real.sqrt (2 * v) ≤ 2 * v := by
    apply Real.sqrt_le_iff.2
    exact ⟨by positivity, le_self_pow₀ (by linarith) (by decide)⟩
  have hchoose : (K.choose i : ℝ) ≤ p ^ i / (i ! : ℝ) :=
    (Nat.choose_le_pow_div i K).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) (by positivity))
  calc
    _ ≤ (p ^ i / (i ! : ℝ)) * (u * (2 * v)) ^ (i + 1) := by
      exact mul_le_mul hchoose (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hroot hu) _) (by positivity) (by positivity)
    _ = (2 * u * v) * (2 * p * u) ^ i * (v ^ i / (i ! : ℝ)) := by
      rw [pow_succ]
      simp only [mul_pow]
      ring
    _ ≤ (2 * u * (2 : ℝ) ^ i) * (2 * p * u) ^ i * Real.exp v := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow i) (by positivity))
          (by positivity)) (Real.pow_div_factorial_le_exp v (by positivity) i)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show v = i * 1 + 1 by dsimp [v]; ring, Real.exp_add, Real.exp_nat_mul]
      simp only [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num]
      ring

/-- Adding a defect with Gaussian moment growth through order (16p) changes the
(p)-th moment by at most a constant times (p u). -/
theorem firstScales_integral_defect {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p u A : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hsmall : 4 * Real.exp 1 * p * u ≤ 1 / 2)
    {X Y : Ω → E} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXp : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ)
    (hX2p : (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ (2 * p)) ∂μ) ≤ ENNReal.ofReal A)
    (hYq : ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
      eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (u * Real.sqrt q)) :
    Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ p) μ ∧
      |(∫ ω, ‖X ω + Y ω‖ ^ p ∂μ) - ∫ ω, ‖X ω‖ ^ p ∂μ| ≤
        4 * Real.exp 1 * Real.sqrt (1 + A) * p * u := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hp1 : 0 ≤ p - 1 := by linarith only [hp]
  let K := ⌈p - 1⌉₊
  have hK : p - 1 ≤ (K : ℝ) := Nat.le_ceil _
  have hKp : (K : ℝ) ≤ p := by
    have := Nat.ceil_lt_add_one hp1
    dsimp only [K]
    linarith
  let B (ω : Ω) := (max 1 ‖X ω‖) ^ (p - 1)
  let D (ω : Ω) := ‖Y ω‖
  let F (ω : Ω) := ‖X ω + Y ω‖ ^ p - ‖X ω‖ ^ p
  let b := Real.sqrt (1 + A)
  let W (i : ℕ) (ω : Ω) := (K.choose i : ℝ) * (B ω * D ω ^ (i + 1))
  have hB : AEMeasurable B μ := (aemeasurable_const.max hX.norm.aemeasurable).pow_const _
  have hD : AEMeasurable D μ := hY.norm.aemeasurable
  have hB0 (ω) : 0 ≤ B ω := Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _
  have hB2 : (∫⁻ ω, (ENNReal.ofReal (B ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (1 + A) := by
    calc
      _ ≤ ∫⁻ ω, 1 + ENNReal.ofReal (‖X ω‖ ^ (2 * p)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (hB0 ω) (by norm_num)]
        unfold B
        rw [← Real.rpow_mul (zero_le_one.trans (le_max_left ..))]
        by_cases hx : ‖X ω‖ ≤ 1
        · rw [max_eq_left hx, Real.one_rpow, ENNReal.ofReal_one]
          exact le_self_add
        · rw [max_eq_right (le_of_not_ge hx)]
          exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
            (le_of_not_ge hx) (by linarith))).trans le_add_self
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
        gcongr
  have hBN : (∫⁻ ω, (ENNReal.ofReal (B ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b :=
    (ENNReal.rpow_le_rpow hB2 (by norm_num)).trans_eq (by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow])
  have hW (i : ℕ) (hi : i ∈ Finset.range (K + 1)) :
      Integrable (W i) μ ∧
        (∫ ω, W i ω ∂μ) ≤ b * (2 * Real.exp 1 * u) * (4 * Real.exp 1 * p * u) ^ i := by
    let q : ℝ := 2 * ((i : ℝ) + 1)
    have hq : 2 ≤ q := by dsimp [q]; linarith only [Nat.cast_nonneg (α := ℝ) i]
    have hiK : (i : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hqmax : q ≤ 16 * p := by dsimp [q]; linarith only [hKp, hiK, hp]
    have hDn :
        (∫⁻ ω, (ENNReal.ofReal (D ω ^ (i + 1))) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((u * Real.sqrt q) ^ (i + 1)) := by
      have hpow (ω : Ω) :
          ENNReal.ofReal (D ω ^ (i + 1)) ^ (2 : ℝ) = ‖D ω‖ₑ ^ q := by
        rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (norm_nonneg (Y ω)) _) (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ D ω from norm_nonneg _),
          Real.enorm_of_nonneg (show 0 ≤ D ω from norm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ D ω from norm_nonneg _) (by positivity)]
        simp only [q, Nat.cast_add, Nat.cast_one, mul_comm]
      simp_rw [hpow]
      have hN := hYq q hq hqmax
      change eLpNorm D (ENNReal.ofReal q) μ ≤ _ at hN
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
        hD.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith only [hq] : 0 ≤ q)] at hN
      have hN' := ENNReal.rpow_le_rpow hN (show 0 ≤ ((i + 1 : ℕ) : ℝ) by positivity)
      have he : 1 / q * ((i + 1 : ℕ) : ℝ) = 1 / 2 := by
        dsimp [q]
        push_cast
        have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [← ENNReal.rpow_mul, he, ENNReal.ofReal_rpow_of_nonneg
        (by positivity) (by positivity), Real.rpow_natCast] at hN'
      exact hN'
    have hW0 (ω : Ω) : 0 ≤ W i ω := by
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 _) (pow_nonneg (norm_nonneg _) _))
    let c := b * (2 * Real.exp 1 * u) * (4 * Real.exp 1 * p * u) ^ i
    have hc : 0 ≤ c := by dsimp [c, b]; positivity
    have hmoment : (∫⁻ ω, ENNReal.ofReal (W i ω) ∂μ) ≤ ENNReal.ofReal c := by
      simp only [W, ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) _), ENNReal.ofReal_mul (hB0 _)]
      have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (B ω) *
          ENNReal.ofReal (D ω ^ (i + 1))) μ :=
        hB.ennreal_ofReal.mul (hD.pow_const (i + 1)).ennreal_ofReal
      rw [lintegral_const_mul'' _ hm]
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
        hB.ennreal_ofReal (hD.pow_const (i + 1)).ennreal_ofReal
      refine (mul_le_mul' le_rfl (hh.trans (mul_le_mul' hBN hDn))).trans ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [c]
      rw [mul_left_comm]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (firstScales_binomial_term hp0 hu hKp i)
          (Real.sqrt_nonneg (1 + A))
    have hi' : Integrable (W i) μ :=
      ⟨(aemeasurable_const.mul (hB.mul (hD.pow_const (i + 1)))).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)).2 (hmoment.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hi', (ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
    rwa [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hW0)]
  have hpt (ω : Ω) : |F ω| ≤ p * ∑ i ∈ Finset.range (K + 1), W i ω := by
    refine (AnomalousScaling.Proof.abs_recurrence_rpow_sub_le hp (X ω) (Y ω)).trans ?_
    have hmain : (‖X ω‖ + D ω) ^ (p - 1) ≤ B ω * (1 + D ω) ^ K := by
      have hmono : ‖X ω‖ + D ω ≤ max 1 ‖X ω‖ * (1 + D ω) := by
        rw [mul_add, mul_one]
        exact add_le_add (le_max_right ..)
          (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
      refine (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hmono hp1).trans ?_
      rw [Real.mul_rpow (zero_le_one.trans (le_max_left ..)) (by dsimp [D]; positivity),
        ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (norm_nonneg _)) hK) (hB0 _)
    calc
      _ ≤ p * (B ω * (1 + D ω) ^ K) * D ω :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hp0) (norm_nonneg _)
      _ = _ := by
        rw [← mul_assoc p (B ω), add_comm 1, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [W, one_pow, mul_one, pow_succ]
        ring
  have hI : Integrable (fun ω ↦ p * ∑ i ∈ Finset.range (K + 1), W i ω) μ :=
    (integrable_finsetSum _ fun i hi ↦ (hW i hi).1).const_mul p
  have hF : Integrable F μ := hI.mono'
    (((hX.add hY).norm.aemeasurable.pow_const p).sub
      (hX.norm.aemeasurable.pow_const p)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt ω)
  have hparent : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ p) μ := by
    apply (hF.add hXp).congr
    exact ae_of_all _ fun ω ↦ sub_add_cancel _ _
  refine ⟨hparent, ?_⟩
  rw [← integral_sub hparent hXp]
  refine abs_integral_le_integral_abs.trans ((integral_mono hF.abs hI hpt).trans ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ (hW i hi).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hW i hi).2) hp0).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : (∑ i ∈ Finset.range (K + 1), (4 * Real.exp 1 * p * u) ^ i) ≤ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) hsmall i
      _ ≤ 2 := by
        have h := geom_sum_mul_of_le_one (show (1 / 2 : ℝ) ≤ 1 by norm_num) (K + 1)
        nlinarith only [h, pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (K + 1)]
  calc
    _ ≤ p * (b * (2 * Real.exp 1 * u) * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by dsimp [b]; positivity)) hp0
    _ = _ := by dsimp only [b]; ring

end AnomalousScaling.Block
