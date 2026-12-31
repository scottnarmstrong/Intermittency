module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
public import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Columns
import AnomalousScaling.Prelim.CountGeo.Family
import AnomalousScaling.Prelim.CountGeo.Summation
import Mathlib.MeasureTheory.Integral.MeanInequalities
import IntermittentField.Inviscid.Selection.Moment
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # Annular columns of a family of variables

Section 11, Step 6c (`12-order.tex:292–296`). For variables `J(Q)` indexed by the Whitney cubes, the column of
the annulus `i` is `∑_{j < i} 3^{-s(i-j)} max_{Q ∈ 𝒲_{i,j}} J(Q)`, `s = 2^{-10}`. If the variables have norms
at most `B` in `L^q`, `q = 4096 d`, then the column has norm at most `A B` in `L²`, with `A` depending only on
`d`: the maximum runs over `C 3^{d(i-j)}` cubes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} {Ω : Type*}

/-- Minkowski's inequality in `L²` for a series of nonnegative variables. -/
theorem lintegral_sq_tsum_le [MeasurableSpace Ω] (μ : Measure Ω) {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ ω, (∑' n, f n ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ∑' n, (∫⁻ ω, f n ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let a (n : ℕ) := (∫⁻ ω, f n ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have h1 (ω : Ω) : (∑' n, f n ω) ^ (2 : ℝ) = ∑' m, ∑' n, f m ω * f n ω := by
    rw [ENNReal.rpow_two, sq, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun m ↦ ENNReal.tsum_mul_left.symm
  have h2 : ∫⁻ ω, (∑' n, f n ω) ^ (2 : ℝ) ∂μ ≤ (∑' n, a n) ^ (2 : ℝ) := by
    simp only [h1]
    have hm (m n : ℕ) : Measurable fun ω ↦ f m ω * f n ω := (hf m).mul (hf n)
    rw [lintegral_tsum fun m ↦ (Measurable.tsum (hm m)).aemeasurable,
      ENNReal.rpow_two, sq, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun m ↦ ?_
    rw [lintegral_tsum fun n ↦ (hm m n).aemeasurable, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      Real.HolderConjugate.two_two (hf m).aemeasurable (hf n).aemeasurable
  refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

/-- The column `∑_{j < i} 3^{-s(i-j)} max_{Q ∈ 𝒲_{i,j}} J(Q)` of the annulus `i`, where `J j y` belongs
to the cube of side `3^j` about `y`. -/
@[expose] noncomputable def annularColumn (J : ℤ → Vec d → Ω → ℝ≥0∞) (i : ℤ) (ω : Ω) : ℝ≥0∞ :=
  whitneyColumn qibS (qibCd d) 0 (J · · ω) i

/-- Each cube of the column is controlled by the column. -/
theorem le_annularColumn (J : ℤ → Vec d → Ω → ℝ≥0∞) {i j : ℤ} (hj : j < i) {y : Vec d}
    (hy : y ∈ whitneyCentres (qibCd d) ∅ 0 i j) (ω : Ω) :
    J j y ω ≤ ENNReal.ofReal ((3 : ℝ) ^ (qibS * ((i : ℝ) - j))) * annularColumn J i ω :=
  le_whitneyColumn qibS (J · · ω) hj hy

variable [NeZero d]

theorem measurable_annularColumn {mΩ : MeasurableSpace Ω} {J : ℤ → Vec d → Ω → ℝ≥0∞} (i : ℤ)
    (h : ∀ j < i, ∀ y ∈ whitneyCentres (qibCd d) ∅ 0 i j, Measurable (J j y)) :
    Measurable (annularColumn J i) := by
  unfold annularColumn whitneyColumn
  refine Measurable.tsum fun n ↦ measurable_const.mul (Measurable.biSup _
    (ncard_whitneyCentres_le (d := d) (Cd := qibCd d) qibCd_ge_hundred ∅ 0 i (i - 1 - n)).1.countable fun y hy ↦ ?_)
  exact h _ (by lia) y hy

/-- The `L²` norm of a column. -/
theorem exists_annularColumn_moment (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (J : ℤ → Vec d → Ω → ℝ≥0∞) (B : ℝ≥0∞), (∀ j y, Measurable (J j y)) →
      (∀ j y, ∫⁻ ω, J j y ω ^ (4096 * d : ℝ) ∂μ ≤ B ^ (4096 * d : ℝ)) → ∀ i : ℤ,
      (∫⁻ ω, annularColumn J i ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal A * B := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set q : ℝ := 4096 * d with hq
  have hq0 : 0 < q := by linarith only [hq, hd]
  set D : ℝ := 2 * 3 ^ d with hD
  have hD1 : 1 ≤ D := by
    have := one_le_pow₀ (n := d) (show (1 : ℝ) ≤ 3 by norm_num)
    linarith only [this, hD]
  set ρ : ℝ := (3 : ℝ) ^ (-(3 * qibS / 4)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos three_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [qibS])
  refine ⟨D * (1 - ρ)⁻¹, mul_pos (by positivity) (inv_pos.2 (sub_pos.2 hρ1)), ?_⟩
  intro Ω _ μ _ J B hJ hB i
  let S (n : ℕ) := whitneyCentres (qibCd d) ∅ (0 : Vec d) i (i - 1 - n)
  have hS (n : ℕ) := ncard_whitneyCentres_le (d := d) (Cd := qibCd d) qibCd_ge_hundred ∅ 0 i (i - 1 - n)
  let V (n : ℕ) (ω : Ω) := ⨆ y ∈ S n, J (i - 1 - n) y ω
  have hV (n : ℕ) : Measurable (V n) := .biSup _ (hS n).1.countable fun y _ ↦ hJ _ y
  -- the maximum over the cubes of one size
  have hVn (n : ℕ) : (∫⁻ ω, V n ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (D * (3 : ℝ) ^ (qibS / 4 * ((n : ℝ) + 1))) * B := by
    let F := (hS n).1.toFinset
    have h1 : ∫⁻ ω, V n ω ^ (2 : ℝ) ∂μ ≤ (∫⁻ ω, V n ω ^ q ∂μ) ^ (2 / q) := by
      have h := IntermittentField.ivselA_lintegral_le_rpow
        (((hV n).pow_const (2 : ℝ)).aemeasurable (μ := μ)) (p := q / 2) (by linarith only [hq, hd])
      simp only [← ENNReal.rpow_mul, one_div_div, mul_div_cancel₀ q (two_ne_zero' ℝ)] at h
      exact h
    have h2 (ω : Ω) : V n ω ^ q ≤ ∑ y ∈ F, J (i - 1 - n) y ω ^ q := by
      refine (ENNReal.rpow_le_rpow (iSup₂_le fun y hy ↦ ?_) hq0.le).trans_eq
        (ENNReal.rpow_inv_rpow hq0.ne' _)
      refine (ENNReal.le_rpow_inv_iff hq0).2 ?_
      exact Finset.single_le_sum (f := fun z ↦ J (i - 1 - n) z ω ^ q) (fun _ _ ↦ zero_le)
        ((hS n).1.mem_toFinset.2 hy)
    have h3 : ∫⁻ ω, V n ω ^ q ∂μ ≤ (F.card : ℝ≥0∞) * B ^ q := by
      refine (lintegral_mono h2).trans ?_
      rw [lintegral_finsetSum _ fun y _ ↦ (hJ _ y).pow_const q, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ hB _ y
    have h4 : (F.card : ℝ) ≤ D * (3 : ℝ) ^ ((d : ℝ) * ((n : ℝ) + 1)) := by
      have hc : (F.card : ℝ) = (S n).ncard := by rw [Set.ncard_eq_toFinset_card _ (hS n).1]
      refine (hc.trans_le (hS n).2).trans_eq ?_
      rw [← Real.rpow_intCast]
      congr 2
      push_cast
      ring
    have h5 : (F.card : ℝ) ^ (1 / q) ≤ D * (3 : ℝ) ^ (qibS / 4 * ((n : ℝ) + 1)) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h4 (by positivity)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul three_pos.le]
      refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
      · refine (Real.rpow_le_rpow_of_exponent_le hD1 ?_).trans_eq (Real.rpow_one D)
        rw [div_le_one hq0]
        linarith only [hq, hd]
      · congr 1
        rw [hq, qibS]
        field_simp
        norm_num
    refine (ENNReal.rpow_le_rpow (h1.trans (ENNReal.rpow_le_rpow h3 (by positivity)))
      (by norm_num)).trans ?_
    rw [← ENNReal.rpow_mul, show 2 / q * (1 / 2) = 1 / q by ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h5) _
  -- the sum over the sizes
  let w (n : ℕ) := (3 : ℝ) ^ (-(qibS * ((n : ℝ) + 1)))
  refine (lintegral_sq_tsum_le μ (f := fun n ω ↦ ENNReal.ofReal (w n) * V n ω)
    fun n ↦ measurable_const.mul (hV n)).trans ?_
  have hterm (n : ℕ) : (∫⁻ ω, (ENNReal.ofReal (w n) * V n ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (D * ρ ^ n) * B := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ))]
    rw [lintegral_const_mul _ ((hV n).pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    refine (mul_le_mul_right (hVn n) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_left_comm, ← Real.rpow_add three_pos, hρ, ← Real.rpow_mul_natCast three_pos.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (by positivity)
    rw [qibS]
    linarith only
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_ofReal_geometric_le (by positivity) hρ0.le hρ1 fun n ↦ le_rfl) _

end QuenchedIntermittency.OrderTiltEvent
