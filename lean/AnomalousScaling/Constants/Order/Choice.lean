module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Constants.Order.Arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The order of the constants (Appendix A)

`exists_order_of_constants` is the order of choice (Q1)–(Q6) of Appendix A,
with Table A.1, as one nested existence statement: a quantity supplied by a
later section is quantified universally, after the constants it may depend on
and before the constants which must be chosen in terms of it.
-/

public section

namespace AnomalousScaling.Constants

open Real

/-- A coefficient `K` of `c²` is absorbed by taking `c ≤ min 1 (b / max K 1)`. -/
private theorem mul_sq_le_of_le_div_max {K b c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : c ≤ b / max K 1) : K * c ^ 2 ≤ b := by
  have hmax : (0 : ℝ) < max K 1 := one_pos.trans_le (le_max_right _ _)
  rw [le_div_iff₀ hmax] at h
  calc
    K * c ^ 2 ≤ max K 1 * c := mul_le_mul (le_max_left _ _)
      (by simpa only [pow_one] using pow_le_pow_of_le_one hc hc1 one_le_two)
      (sq_nonneg c) hmax.le
    _ = c * max K 1 := mul_comm _ _
    _ ≤ b := h

/-- (Q2): the geometric constants. -/
private theorem exists_geometry {κ Chom : ℝ} (hκ : 2 / 3 < κ) (hChom : 8 ≤ Chom) :
    ∃ (cH : ℝ) (J j J0 Nstar : ℕ) (sf s0 aStar : ℝ),
      cH = (2 * Chom * log 3)⁻¹ ∧ 0 < cH ∧ cH < 1 / 16 ∧
      1 ≤ J ∧ 1 / 4 < J * κ * cH ∧ 2 * J + 2 ≤ j ∧ J0 = j + J + 1 ∧
      Nstar = j + 3 * J + 3 ∧ 4 ≤ j ∧ j + 2 ≤ J0 ∧ 1 / 2 < j * κ * cH ∧ 8 < j * κ ∧
      0 < sf ∧ sf ≤ (128 * (Nstar : ℝ))⁻¹ ∧ 0 < s0 ∧ s0 < min (1 / 32) (sf / 8) ∧
      aStar = 32 := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have h3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_one_lt_d9.trans (by norm_num)
  set cH := (2 * Chom * log 3)⁻¹ with hcH
  have hden : 16 < 2 * Chom * log 3 := by
    nlinarith only [h3, mul_le_mul_of_nonneg_right hChom (zero_le_one.trans h3.le)]
  have hcH0 : 0 < cH := inv_pos.2 (by linarith only [hden])
  have hcH16 : cH < 1 / 16 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) hden
  have hκcH : 0 < κ * cH := mul_pos hκ0 hcH0
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / 4 / (κ * cH))
  rw [div_lt_iff₀ hκcH, ← mul_assoc] at hJ
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, Nat.cast_zero, zero_mul, zero_mul] at hJ
    norm_num at hJ
  have hj : 1 / 2 < ((2 * J + 2 : ℕ) : ℝ) * κ * cH := by
    push_cast
    linarith only [hJ, hκcH]
  have hjκ : 8 < ((2 * J + 2 : ℕ) : ℝ) * κ := by
    have h16 := mul_le_mul_of_nonneg_left hcH16.le
      (show 0 ≤ ((2 * J + 2 : ℕ) : ℝ) * κ by positivity)
    linarith only [hj, h16]
  set Nstar := (2 * J + 2) + 3 * J + 3 with hNstar
  have hN0 : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by lia)
  set sf := (128 * (Nstar : ℝ))⁻¹ with hsf
  have hsf0 : 0 < sf := by positivity
  have hm : 0 < min (1 / 32) (sf / 8) := lt_min (by norm_num) (by positivity)
  exact ⟨cH, J, 2 * J + 2, (2 * J + 2) + J + 1, Nstar, sf, min (1 / 32) (sf / 8) / 2, 32,
    hcH, hcH0, hcH16, hJ1, hJ, le_rfl, rfl, hNstar, by lia, by lia, hj, hjκ,
    hsf0, le_rfl, half_pos hm, half_lt_self hm, rfl⟩

/-- (Q4): the power `N`. -/
private theorem exists_power {κ s0 : ℝ} (hs0 : 0 < s0) (E : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ E + max 1 (20 * log 3 / κ) < N * s0 * log 3 ∧
      max (E * κ / log 3 + 20) (E / log 3 + 2) < (N : ℝ) / 4 := by
  have hs : 0 < s0 * log 3 := mul_pos hs0 (log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max ((E + max 1 (20 * log 3 / κ)) / (s0 * log 3))
    (4 * max (E * κ / log 3 + 20) (E / log 3 + 2))))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hs, ← mul_assoc] at hN
  exact ⟨N, Nat.one_le_cast.1 hN.1.le, hN.2.1, by linarith only [hN.2.2]⟩

/-- (Q6) and Table A.1: the threshold `γ₀`, after the range constant `c`. -/
private theorem exists_threshold {κ cstar Cd c K E C' : ℝ} (hκ : 2 / 3 < κ)
    (hcstar : 0 < cstar) (hCd : 0 < Cd) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hK : 0 < K) {N : ℕ}
    (hN : E * κ / log 3 + 10 < N / 4) (γthr hmin Cmol : ℝ) {M c₁ : ℝ} (hγthr : 0 < γthr)
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ γ₀ ≤ γthr ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        γ ≤ Cd ^ (-10 : ℤ) * cstar ^ 10 ∧
        ∀ h : ℕ, (h : ℤ) = ⌈κ * |logb 3 γ|⌉ →
          32 ≤ h ∧ hmin ≤ h ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧
          (∀ p : ℝ, p ^ 2 * γ * h ≤ c ^ 2 → M * γ * (h : ℝ) ^ 2 * (p + h) ≤ c₁) ∧
          K ^ (N + 1) * exp E * (h : ℝ) ^ (K * N) * γ ^ ((N : ℝ) / 4 - E * κ / log 3) ≤
            γ ^ 10 ∧
          C' * (1 + Cmol) ≤ h := by
  obtain ⟨γh, hγh, hγh256, Hh⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ
    (max 32 (max hmin (C' * (1 + Cmol)))) one_pos 9 one_pos
  obtain ⟨γM, hγM, -, HM⟩ := exists_threshold_moment_order hκ hM hc₁
  obtain ⟨γK, hγK, -, HK⟩ := exists_threshold_rare_power hκ hK hN
  have hd : 0 < Cd ^ (-10 : ℤ) * cstar ^ 10 := mul_pos (zpow_pos hCd _) (pow_pos hcstar _)
  refine ⟨min γh (min γM (min γK (min γthr (Cd ^ (-10 : ℤ) * cstar ^ 10)))),
    lt_min hγh (lt_min hγM (lt_min hγK (lt_min hγthr hd))),
    (min_le_left _ _).trans hγh256, ?_, fun γ hγ hγ₀ ↦ ?_⟩
  · exact (min_le_right _ _).trans <| (min_le_right _ _).trans <|
      (min_le_right _ _).trans (min_le_left _ _)
  simp only [le_min_iff] at hγ₀
  obtain ⟨h1, h2, h3, -, h5⟩ := hγ₀
  refine ⟨h5, fun h hh ↦ ?_⟩
  obtain ⟨hlow, hnine⟩ := Hh γ hγ h1 h hh
  simp only [max_le_iff] at hlow
  rw [rpow_one, rpow_ofNat] at hnine
  exact ⟨by exact_mod_cast hlow.1, hlow.2.1, hnine,
    fun p hp ↦ HM γ hγ h2 h hh p c hc hc1 hp, HK γ hγ h3 h hh, hlow.2.2⟩

/-- **Appendix A, (Q1)–(Q6).** The constants can be chosen in the stated order.

* (Q1) `Cex`, `Cchi`, `Ctr`, `cb` are the constants of Section 8 and `Chom` that
  of Lemma `l.pre.homog`(c); `cstar`, `κ` are data and `Cd` is that of
  `e.intro.sigma`.
* (Q2), (Q3) `M0` is the integer of Section 12 and `Estar` the largest cap
  exponent; both may depend on the geometric constants, and neither on `N`.
* (Q5) `Cfr` may depend on `qstar`. Then `c0` is the smallest of the numbers
  `c₀` of the statements used, `cblk` that of Proposition `p.block`(b), and `C'`
  the constant of Lemma `l.induction` for the largest `C`.
* (Q6) After `c`: `γthr` is the smallest of the thresholds `γ₀(c)` of the
  statements used, `hmin` the largest lower bound on `h` of the constructions,
  `M`, `c₁` bound the moment orders `M (p + h) ≤ c₁ / (γ h²)`, and `Cmol` is the
  molecular constant, on which `c` therefore does not depend. -/
theorem exists_order_of_constants {κ cstar Cd Chom cb : ℝ} (Cex Cchi Ctr : ℝ)
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) (hCd : 0 < Cd) (hChom : 8 ≤ Chom) (hcb : 0 < cb) :
    -- (Q1)
    ∃ Cδ cT : ℝ, 1 ≤ Cδ ∧ 48 * Cex ≤ Cδ ∧ 8 * √8 * Cchi * Ctr * Cex ≤ Cδ ∧
      0 < cT ∧ cT ≤ cb ∧ cT ≤ 1 ∧
    -- (Q2)
    ∃ (cH : ℝ) (J j J0 Nstar : ℕ) (sf s0 aStar : ℝ),
      cH = (2 * Chom * log 3)⁻¹ ∧ 0 < cH ∧ cH < 1 / 16 ∧
      1 ≤ J ∧ 1 / 4 < J * κ * cH ∧ 2 * J + 2 ≤ j ∧ J0 = j + J + 1 ∧
      Nstar = j + 3 * J + 3 ∧ 4 ≤ j ∧ j + 2 ≤ J0 ∧ 1 / 2 < j * κ * cH ∧ 8 < j * κ ∧
      0 < sf ∧ sf ≤ (128 * (Nstar : ℝ))⁻¹ ∧ 0 < s0 ∧ s0 < min (1 / 32) (sf / 8) ∧
      aStar = 32 ∧
    -- (Q3), (Q4)
    ∀ (M0 : ℕ) (Estar : ℝ),
    ∃ N D qstar : ℕ, 1 ≤ N ∧
      Estar + max 1 (20 * log 3 / κ) < N * s0 * log 3 ∧
      max (Estar * κ / log 3 + 20) (Estar / log 3 + 2) < (N : ℝ) / 4 ∧
      2 ^ 12 * N + 8 * (M0 + 1) ≤ D ∧ qstar = 16 * (D + 3) ∧
    -- (Q5)
    ∀ Cfr : ℝ,
    ∃ (Ct : ℝ) (Mstar : ℕ) (Ccirc : ℝ), 1 ≤ Ct ∧ Cfr ≤ Ct ∧
      Mstar = 2 ^ 14 * N * qstar ∧ 1 ≤ Ccirc ∧ 2 ^ 6 * (Mstar : ℝ) ≤ Ccirc ∧
    ∀ c0 cblk C' : ℝ, 0 < c0 → 0 < cblk →
    -- (Q6): the range constant
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ c0 ∧ J0 * c ^ 2 ≤ 1 ∧
      256 * (qstar : ℝ) ^ 2 * (j + 1) * c ^ 2 ≤ cblk ∧ C' * c ^ 2 ≤ 1 ∧
    -- (Q6): the threshold
    ∀ γthr hmin M c₁ Cmol : ℝ, 0 < γthr → 0 ≤ M → 0 < c₁ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ γ₀ ≤ γthr ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        γ ≤ Cd ^ (-10 : ℤ) * cstar ^ 10 ∧
        ∀ h : ℕ, (h : ℤ) = ⌈κ * |logb 3 γ|⌉ →
          32 ≤ h ∧ hmin ≤ h ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧
          (∀ p : ℝ, p ^ 2 * γ * h ≤ c ^ 2 → M * γ * (h : ℝ) ^ 2 * (p + h) ≤ c₁) ∧
          Ccirc ^ (N + 1) * exp Estar * (h : ℝ) ^ (Ccirc * N) *
              γ ^ ((N : ℝ) / 4 - Estar * κ / log 3) ≤ γ ^ 10 ∧
          C' * (1 + Cmol) ≤ h := by
  refine ⟨max 1 (max (48 * Cex) (8 * √8 * Cchi * Ctr * Cex)), min cb 1, le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    lt_min hcb one_pos, min_le_left _ _, min_le_right _ _, ?_⟩
  obtain ⟨cH, J, j, J0, Nstar, sf, s0, aStar, hcH, hcH0, hcH16, hJ1, hJ, hj, hJ0, hNstar,
    hj4, hjJ0, hjcH, hjκ, hsf0, hsf, hs0, hs0sf, haStar⟩ := exists_geometry hκ hChom
  refine ⟨cH, J, j, J0, Nstar, sf, s0, aStar, hcH, hcH0, hcH16, hJ1, hJ, hj, hJ0, hNstar,
    hj4, hjJ0, hjcH, hjκ, hsf0, hsf, hs0, hs0sf, haStar, fun M0 Estar ↦ ?_⟩
  obtain ⟨N, hN1, hNs, hN4⟩ := exists_power (κ := κ) hs0 Estar
  set D := 2 ^ 12 * N + 8 * (M0 + 1)
  refine ⟨N, D, 16 * (D + 3), hN1, hNs, hN4, le_rfl, rfl, fun Cfr ↦ ?_⟩
  set qstar := 16 * (D + 3)
  set Mstar := 2 ^ 14 * N * qstar
  have hM1 : 1 ≤ Mstar := Nat.mul_pos (Nat.mul_pos (by decide) hN1) (by lia)
  have hCcirc : (1 : ℝ) ≤ 2 ^ 6 * (Mstar : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.2 hM1)
  refine ⟨max 1 Cfr, Mstar, 2 ^ 6 * (Mstar : ℝ), le_max_left _ _, le_max_right _ _, rfl,
    hCcirc, le_rfl, fun c0 cblk C' hc0 hcblk ↦ ?_⟩
  set c := min (min 1 c0) (min (1 / max (J0 : ℝ) 1)
    (min (cblk / max (256 * (qstar : ℝ) ^ 2 * (j + 1)) 1) (1 / max C' 1))) with hcdef
  have hmax : ∀ x : ℝ, (0 : ℝ) < max x 1 := fun x ↦ one_pos.trans_le (le_max_right _ _)
  have hc : 0 < c := lt_min (lt_min one_pos hc0) <| lt_min (div_pos one_pos (hmax _)) <|
    lt_min (div_pos hcblk (hmax _)) (div_pos one_pos (hmax _))
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrest := min_le_right (min 1 c0) (min (1 / max (J0 : ℝ) 1)
    (min (cblk / max (256 * (qstar : ℝ) ^ 2 * (j + 1)) 1) (1 / max C' 1)))
  rw [← hcdef] at hrest
  simp only [le_min_iff] at hrest
  refine ⟨c, hc, hc1, (min_le_left _ _).trans (min_le_right _ _),
    mul_sq_le_of_le_div_max hc.le hc1 hrest.1, mul_sq_le_of_le_div_max hc.le hc1 hrest.2.1,
    mul_sq_le_of_le_div_max hc.le hc1 hrest.2.2,
    fun γthr hmin M c₁ Cmol hγthr hM hc₁ ↦ ?_⟩
  have h10 : Estar * κ / log 3 + 10 < (N : ℝ) / 4 := by
    linarith only [(le_max_left _ _).trans_lt hN4]
  exact exists_threshold hκ hcstar hCd hc.le hc1 (one_pos.trans_le hCcirc) h10
    γthr hmin Cmol hγthr hM hc₁

end AnomalousScaling.Constants
