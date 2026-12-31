module

public import Mathlib.Probability.Independence.Basic
public import Algsuperdiff.Section4.Probability.ScalesConcentration.Statement

/-!
# Concentration for scales, on every window

AZ Lemma `l.pre.homog`(i) (`05:109`): ABK26 Proposition D.1, (D.3), in the form used at
`05-preliminaries.tex:280`. The library theorem `p_concentration_for_scales_Cstar` is stated on the
windows `{0, …, m}` with `r ≤ m` and assumes independence of the columns in residue classes. Here
the window `{m₀, …, m₀+m}` is arbitrary, the independence is the printed one (column sets at
distance at least `r`), and the weighted row sums are taken in `ℝ≥0∞`. The price is the factor
`r + 1` under the root in the threshold (`r = 3` in AZ). The window `{0, …, m}`, shorter than `r`
or not, is `concentration_for_scales_columns`, which only needs the independence of the columns in
residue classes.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Section4.Probability.ScalesConcentration
open scoped ENNReal

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℤ → ℤ → Ω → ℝ} {r : ℕ}

/-- A row of a nonnegative array with unit `q`-th moments has a.s. finite weighted sum. -/
private theorem ae_tsum_wt_ne_top {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s)
    (hX : ∀ k j, Measurable (X k j)) (hnn : ∀ k j ω, 0 ≤ X k j ω)
    (hmom : ∀ k j, ∫⁻ ω, ENNReal.ofReal (X k j ω ^ q) ∂P ≤ 1) (k : ℤ) :
    ∀ᵐ ω ∂P, (∑' j : ℤ, ENNReal.ofReal (wt s k j * X k j ω)) ≠ ∞ := by
  have hm : ∀ j, Measurable fun ω ↦ ENNReal.ofReal (wt s k j * X k j ω) := fun j ↦
    ((hX k j).const_mul _).ennreal_ofReal
  have hone : ∀ j, ∫⁻ ω, ENNReal.ofReal (X k j ω) ∂P ≤ 2 := by
    intro j
    have hpt : ∀ ω, ENNReal.ofReal (X k j ω) ≤ 1 + ENNReal.ofReal (X k j ω ^ q) := by
      intro ω
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hnn _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (X k j ω) 1 with h | h
      · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (hnn _ _ _) _))
      · have := Real.rpow_le_rpow_of_exponent_le h.le hq
        rw [Real.rpow_one] at this
        linarith
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ← one_add_one_eq_two]
    exact add_le_add le_rfl (hmom k j)
  have hwt : Summable fun j : ℤ ↦ wt s k j := by
    have hq0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-s) := Real.rpow_nonneg zero_le_three _
    have h := summable_pow_natAbs hq0
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs))
    have h' := (Equiv.subLeft k).summable_iff.2 h
    refine h'.congr fun j ↦ ?_
    change ((3 : ℝ) ^ (-s)) ^ (k - j).natAbs = wt s k j
    rw [wt, idist, ← Real.rpow_mul_natCast zero_le_three, neg_mul, Nat.cast_natAbs]
    push_cast
    rfl
  have hfin : ∫⁻ ω, ∑' j : ℤ, ENNReal.ofReal (wt s k j * X k j ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun j ↦ (hm j).aemeasurable]
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hwt.tsum_ofReal_ne_top (ENNReal.ofNat_ne_top (n := 2))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun j ↦ ?_
    simp only [ENNReal.ofReal_mul (wt_nonneg s k j)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hone j) _
  exact (ae_lt_top (Measurable.tsum hm) hfin).mono fun ω h ↦ h.ne

/-- **ABK26 Proposition D.1, (D.3)**, on every window `{0, …, m}`, also `m < r`, for columns
independent in each residue class modulo `r`. -/
theorem concentration_for_scales_columns
    {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s) (hs1 : s ≤ 1) (hsq : 1 ≤ s * q) (hr : 1 ≤ r)
    (hX : ∀ k j, Measurable (X k j)) (hnn : ∀ k j ω, 0 ≤ X k j ω)
    (hmom : ∀ k j, ∫⁻ ω, ENNReal.ofReal (X k j ω ^ q) ∂P ≤ 1)
    (hindep : ColumnsIndep P X r) (m : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    P {ω | θ * (m + 1) < ((Finset.Icc (0 : ℤ) m).filter fun k : ℤ ↦
          ENNReal.ofReal (9 * s⁻¹ * Cstar ^ (1 / q) * (θ / (r + 1)) ^ (-1 / q)) <
            ∑' j : ℤ, ENNReal.ofReal (wt s k j * X k j ω)).card} ≤
      ENNReal.ofReal (Real.exp (-(s * q * θ) / (16 * r) * (m + 1))) := by
  classical
  have hq0 : 0 < q := one_pos.trans_le hq
  set M : ℕ := max m r with hM
  set θ' : ℝ := θ * (m + 1) / (M + 1) with hθ'
  have hMpos : (0 : ℝ) < M + 1 := by positivity
  have hmM : (m : ℝ) + 1 ≤ M + 1 := by
    have : (m : ℝ) ≤ M := by exact_mod_cast le_max_left m r
    linarith
  have hθ'0 : 0 < θ' := div_pos (mul_pos hθ (by positivity)) hMpos
  have hθ'1 : θ' ≤ 1 := by
    rw [hθ', div_le_one hMpos]
    exact (mul_le_of_le_one_left (by positivity) hθ1).trans hmM
  have hprod : θ' * (M + 1) = θ * (m + 1) := by
    rw [hθ', div_mul_cancel₀ _ hMpos.ne']
  have hratio : (M + 1 : ℝ) ≤ ((r : ℝ) + 1) * (m + 1) := by
    have h : M + 1 ≤ (r + 1) * (m + 1) := by
      have hexp : (r + 1) * (m + 1) = r * m + r + m + 1 := by ring
      have : M ≤ r + m := max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      lia
    exact_mod_cast h
  -- the threshold of the window `{0, …, M}` at density `θ'` is below ours
  have h0 : 0 ≤ 9 * s⁻¹ * Cstar ^ (1 / q) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hs.le)) (Real.rpow_nonneg Cstar_pos.le _)
  have hthr : 9 * s⁻¹ * Cstar ^ (1 / q) * θ' ^ (-1 / q) ≤
      9 * s⁻¹ * Cstar ^ (1 / q) * (θ / (r + 1)) ^ (-1 / q) := by
    have hle : θ / ((r : ℝ) + 1) ≤ θ' := by
      rw [hθ', div_le_div_iff₀ (by positivity) hMpos]
      calc θ * (M + 1) ≤ θ * (((r : ℝ) + 1) * (m + 1)) := mul_le_mul_of_nonneg_left hratio hθ.le
        _ = θ * (m + 1) * ((r : ℝ) + 1) := by ring
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hθ (by positivity)) hle
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq0.le)) h0
  have hlib := p_concentration_for_scales_Cstar P X hq hs hs1 hsq hr hX hnn hmom hindep M θ'
    (by exact_mod_cast le_max_right m r) hθ'0 hθ'1
  have hrate : -(s * q * θ') / (16 * (r : ℝ)) * (M + 1) =
      -(s * q * θ) / (16 * r) * (m + 1) := by
    calc -(s * q * θ') / (16 * (r : ℝ)) * (M + 1)
        = -(s * q * (θ' * (M + 1))) / (16 * r) := by ring
      _ = _ := by rw [hprod]; ring
  rw [hrate] at hlib
  refine le_trans (measure_mono_ae ?_) hlib
  filter_upwards [ae_all_iff.2 fun k ↦ ae_tsum_wt_ne_top hq hs hX hnn hmom k] with ω hfin
  intro hω
  change θ * (m + 1) < _ at hω
  rw [one_div, lt_inv_mul_iff₀ hMpos, mul_comm, hprod, Finset.sum_boole]
  refine hω.trans_le (Nat.cast_le.2 (Finset.card_le_card fun k hk ↦ ?_))
  rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  obtain ⟨⟨hk1, hk2⟩, hbig⟩ := hk
  have hM' : (m : ℤ) ≤ M := by exact_mod_cast le_max_left m r
  refine ⟨⟨hk1, hk2.trans hM'⟩, hthr.trans_lt ?_⟩
  have hnn' : ∀ j, 0 ≤ wt s k j * X k j ω := fun j ↦ mul_nonneg (wt_nonneg _ _ _) (hnn _ _ _)
  have hsum : Summable fun j ↦ wt s k j * X k j ω :=
    (ENNReal.summable_toReal (hfin k)).congr fun j ↦ ENNReal.toReal_ofReal (hnn' j)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn' hsum] at hbig
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (hthr.trans' (mul_nonneg h0 (Real.rpow_nonneg hθ'0.le _)))).1 hbig

end AnomalousScaling
