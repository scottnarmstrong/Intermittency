module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Smallness of the disorder, and the random radius

AZ `sections/08-weighted.tex:439-451`: the properties of `h = ⌈κ |log₃ γ|⌉` for small `γ` which
the proof of `l.wt.transfer`(b) uses, and the radius `𝔯' = 2^N 𝔯_*`, the least one of this form
which is at least `q (𝔯 + Z)`.
-/

public section

namespace AnomalousScaling.Weighted

/-- `h² √γ ≤ 1` if `γ ≤ (8κ+1)^{-8}`. -/
private theorem transferB_sq_mul_sqrt_le {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hγk : γ ≤ ((8 * κ + 1)⁻¹) ^ 8) {h : ℕ}
    (hh : (h : ℝ) ≤ κ * |Real.logb 3 γ| + 1) : (h : ℝ) ^ 2 * Real.sqrt γ ≤ 1 := by
  set e : ℝ := γ ^ (1 / 8 : ℝ) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hγ _
  have he1 : e ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)
  have he8 : e ^ 8 = γ := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num
  have he4 : Real.sqrt γ = e ^ 4 := by
    rw [← he8, show e ^ 8 = (e ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg he0.le _)]
  have hek : e ≤ (8 * κ + 1)⁻¹ := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (inv_nonneg.2 (by positivity)) ?_
    rw [he8]
    exact hγk
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog : |Real.logb 3 γ| ≤ 8 * e⁻¹ := by
    have h1 : Real.log γ⁻¹ ≤ (γ⁻¹) ^ (1 / 8 : ℝ) / (1 / 8) :=
      Real.log_le_rpow_div (inv_nonneg.2 hγ.le) (by norm_num)
    rw [Real.inv_rpow hγ.le, ← he, Real.log_inv, div_div_eq_mul_div, div_one, mul_comm] at h1
    rw [Real.logb, abs_div, abs_of_nonpos (Real.log_nonpos hγ.le hγ1),
      abs_of_pos (zero_lt_one.trans_le h3)]
    exact (div_le_self (neg_nonneg.2 (Real.log_nonpos hγ.le hγ1)) h3).trans h1
  have hhe : (h : ℝ) * e ≤ 8 * κ + 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hlog hκ.le) le_rfl)) he0.le
    have h2 : (κ * (8 * e⁻¹) + 1) * e = 8 * κ + e := by
      field_simp
    linarith only [h1, h2, he1]
  have h1 : (h : ℝ) * e ^ 2 ≤ 1 := by
    have h2 := mul_le_mul hhe hek he0.le (by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at h2
    linear_combination h2
  have h4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg h) (sq_nonneg e)) h1 2
  rw [one_pow] at h4
  rw [he4]
  linear_combination h4

/-- The facts about `h` used in the transfer, for small `γ`. -/
theorem exists_transferB_small {κ : ℝ} (hκ : 2 / 3 < κ) {csg : ℝ} (hcsg : 0 < csg) (Q : ℝ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {Cθ : ℝ} (hCθ : 0 < Cθ) (A : ℝ) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → γ ≤ 1 / 256 →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
        1 ≤ h ∧ Cθ * (γ * (h : ℝ) ^ 2) ≤ 1 / 4 ∧ γ * (h : ℝ) ^ 2 ≤ Real.sqrt γ ∧
          (h : ℝ) ^ 2 * Real.sqrt γ ≤ 1 ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧ A ≤ (3 : ℝ) ^ h ∧
          128 * Q * shellRatio γ h ^ 2 ≤ csg ∧ (h : ℝ) * (3 : ℝ) ^ (-(s₀ * (h : ℝ))) ≤ 1 ∧
          |Real.log γ| ≤ 2 * h := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  set H : ℝ := max (max A 1) (max (128 * Q / csg) (2 / s₀ ^ 2)) with hH
  refine ⟨min (min (((8 * κ + 1)⁻¹) ^ 8) (((4 * Cθ)⁻¹) ^ 2)) ((3 : ℝ) ^ (-(H / κ))),
    lt_min (lt_min (by positivity) (by positivity)) (Real.rpow_pos_of_pos three_pos _),
    fun γ hγ hγ1' hγ256 h hh ↦ ?_⟩
  have hγk : γ ≤ ((8 * κ + 1)⁻¹) ^ 8 := hγ1'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγθ : γ ≤ ((4 * Cθ)⁻¹) ^ 2 := hγ1'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγH : γ ≤ (3 : ℝ) ^ (-(H / κ)) := hγ1'.trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have hb := AnomalousScaling.Range.block_length_bounds hh
  have hHh : H ≤ (h : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 3) (by norm_num) hγ hγH
    rw [Real.logb_rpow three_pos (by norm_num)] at h1
    have h2 : H / κ ≤ |Real.logb 3 γ| := (le_neg.1 h1).trans (neg_le_abs _)
    rw [div_le_iff₀' hκ0] at h2
    exact h2.trans hb.1
  have hA : A ≤ (h : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hHh
  have h1h : (1 : ℝ) ≤ (h : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hHh
  have hQh : 128 * Q / csg ≤ (h : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hHh
  have hsh : 2 / s₀ ^ 2 ≤ (h : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hHh
  have h0h : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans_le h1h
  have hpow : (h : ℝ) ≤ (3 : ℝ) ^ h := by
    exact_mod_cast (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le
  have hsq := transferB_sq_mul_sqrt_le hκ0 hγ hγ1 hγk hb.2
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hγsq : γ * (h : ℝ) ^ 2 ≤ Real.sqrt γ := by
    have := mul_le_mul_of_nonneg_left hsq hsγ0
    rw [mul_one, mul_left_comm, Real.mul_self_sqrt hγ.le, mul_comm] at this
    exact this
  have hsγ : Real.sqrt γ ≤ (4 * Cθ)⁻¹ :=
    (Real.sqrt_le_left (inv_nonneg.2 (by positivity))).2 hγθ
  have hθ : Cθ * (γ * (h : ℝ) ^ 2) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (hγsq.trans hsγ) hCθ.le).trans_eq ?_
    field_simp
  have h3γ : (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 := by
    have h1 : γ * (h : ℝ) ≤ 1 / 2 := by
      have h2 : γ * (h : ℝ) ≤ γ * (h : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ h1h two_ne_zero) hγ.le
      have h3 : Real.sqrt γ ≤ 1 / 2 :=
        (Real.sqrt_le_left (by norm_num)).2 (hγ256.trans (by norm_num))
      exact h2.trans (hγsq.trans h3)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left zero_le_two]
    norm_num
  have hq : 128 * Q * shellRatio γ h ^ 2 ≤ csg := by
    have h1 : shellRatio γ h ^ 2 ≤ (h : ℝ)⁻¹ := by
      have h2 : shellRatio γ h ^ 2 ≤ ((3 : ℝ) ^ h)⁻¹ := by
        rw [shellRatio, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_three,
          ← Real.rpow_natCast (3 : ℝ) h, ← Real.rpow_neg zero_le_three]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 : γ * (h : ℝ) ≤ 1 / 256 * h := mul_le_mul_of_nonneg_right hγ256 h0h.le
        push_cast
        linarith only [h3, h0h]
      exact h2.trans (inv_anti₀ h0h hpow)
    have h0 : 0 ≤ shellRatio γ h ^ 2 := sq_nonneg _
    rcases le_total Q 0 with hQ | hQ
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hQ]) h0).trans hcsg.le
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h0h]
    rw [div_le_iff₀' hcsg] at hQh
    exact hQh
  have hs : (h : ℝ) * (3 : ℝ) ^ (-(s₀ * (h : ℝ))) ≤ 1 := by
    rw [Real.rpow_neg zero_le_three, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos three_pos _)]
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    set x := s₀ * (h : ℝ) with hx
    have hx0 : 0 ≤ x := mul_nonneg hs₀.le h0h.le
    have h4 : Real.exp x ≤ (3 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos three_pos]
      exact Real.exp_le_exp.2 (le_mul_of_one_le_left hx0 h3)
    have h5 := Real.quadratic_le_exp_of_nonneg hx0
    have h6 : (h : ℝ) ≤ x ^ 2 / 2 := by
      rw [div_le_iff₀' (pow_pos hs₀ 2)] at hsh
      have := mul_le_mul_of_nonneg_right hsh h0h.le
      rw [hx]
      linear_combination (1 / 2 : ℝ) * this
    linarith only [h4, h5, h6, hx0]
  have hlog := AnomalousScaling.Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ hh
  exact ⟨by exact_mod_cast h1h, hθ, hγsq, hsq, h3γ, hA.trans hpow, hq, hs, hlog.1.trans hlog.2⟩

/-! ### The random radius -/

/-- The least `N` with `q (𝔯 + Z) ≤ 2^N 𝔯_*`. -/
@[expose] noncomputable def transferIndex (q r rs z : ℝ) : ℕ :=
  sInf {n : ℕ | q * (r + z) ≤ 2 ^ n * rs}

private theorem transferB_index_nonempty {rs : ℝ} (hrs : 0 < rs) (a : ℝ) :
    {n : ℕ | a ≤ 2 ^ n * rs}.Nonempty := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / rs) (one_lt_two (α := ℝ))
  exact ⟨n, ((div_lt_iff₀ hrs).1 hn).le⟩

theorem le_two_pow_transferIndex {q r rs : ℝ} (hrs : 0 < rs) (z : ℝ) :
    q * (r + z) ≤ 2 ^ transferIndex q r rs z * rs :=
  Nat.sInf_mem (transferB_index_nonempty hrs (q * (r + z)))

theorem measurable_transferIndex {q r rs : ℝ} (hq : 0 ≤ q) (hrs : 0 < rs) :
    Measurable (transferIndex q r rs) := by
  refine Monotone.measurable fun a b hab ↦ Nat.sInf_le ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) hq).trans
    (le_two_pow_transferIndex hrs b)

/-- `𝔯' ≤ max{𝔯_*, 2 q (𝔯 + Z)}`. -/
theorem two_pow_transferIndex_le (q r rs z : ℝ) :
    2 ^ transferIndex q r rs z * rs ≤ max rs (2 * (q * (r + z))) := by
  rcases Nat.eq_zero_or_eq_succ_pred (transferIndex q r rs z) with h | h
  · rw [h, pow_zero, one_mul]
    exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  have hlt : (transferIndex q r rs z).pred < transferIndex q r rs z := by
    rw [Nat.pred_eq_sub_one]
    lia
  have h1 : ¬ q * (r + z) ≤ 2 ^ (transferIndex q r rs z).pred * rs :=
    fun hc ↦ Nat.notMem_of_lt_sInf hlt hc
  rw [h, pow_succ]
  linarith only [not_le.1 h1]

/-- `𝔯'² - 𝔯² ≤ 𝔯_*² - 𝔯²/2 + 8 q² Z²` if `16 q² ≤ 1`. -/
theorem sq_two_pow_transferIndex_le {q r rs z : ℝ} (hrs : 0 < rs) (hq2 : 16 * q ^ 2 ≤ 1) :
    (2 ^ transferIndex q r rs z * rs) ^ 2 ≤ rs ^ 2 + r ^ 2 / 2 + 8 * q ^ 2 * z ^ 2 := by
  have h1 := two_pow_transferIndex_le q r rs z
  have h2 : 0 ≤ 2 ^ transferIndex q r rs z * rs := by positivity
  have h3 := pow_le_pow_left₀ h2 h1 2
  have h4 : max rs (2 * (q * (r + z))) ^ 2 ≤ rs ^ 2 + (2 * (q * (r + z))) ^ 2 := by
    rcases le_total rs (2 * (q * (r + z))) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h5 : (2 * (q * (r + z))) ^ 2 ≤ 8 * q ^ 2 * r ^ 2 + 8 * q ^ 2 * z ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg q) (sq_nonneg (r - z))]
  have h6 : 8 * q ^ 2 * r ^ 2 ≤ r ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hq2 (sq_nonneg r)
    linarith only [this]
  linarith only [h3, h4, h5, h6]

end AnomalousScaling.Weighted
