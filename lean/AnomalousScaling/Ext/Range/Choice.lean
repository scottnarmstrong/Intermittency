module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Weighted.Defs.Observables
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Analysis.MeanInequalitiesPow
import AnomalousScaling.Constants.Order.Arithmetic
import AnomalousScaling.Constants.Order.Choice
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A for the pressure range

*The multifractal structure* fixes the stronger first choice and uses the same Appendix A budgets
for the range beginning at one.
-/

public section

namespace AnomalousScaling.Constants

open Real Homogenization Book.Ch02

/-- *The multifractal structure*, Lemma 6.1(i): the quadratic growth exponent from order one. -/
theorem growthExponent_bounds_of_one_le (d : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    p ^ 2 / (2 * ((d : ℝ) + 2)) ≤ growthExponent d p ∧
    growthExponent d p ≤ p ^ 2 / 2 ∧
    p / growthExponent d p ≤ 2 * ((d : ℝ) + 2) / ((d : ℝ) + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : 0 < 2 * ((d : ℝ) + 2) := by positivity
  have hA : 0 < growthExponent d p := by unfold growthExponent; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold growthExponent
    exact div_le_div_of_nonneg_right
      (by nlinarith only [mul_nonneg hp0.le hd0]) hden.le
  · unfold growthExponent
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [mul_nonneg (mul_nonneg hp0.le hd0) (sub_nonneg.mpr hp), sq_nonneg p]
  · rw [div_le_div_iff₀ hA (by positivity), growthExponent, mul_div_cancel₀ _ hden.ne']
    linarith only [mul_le_mul_of_nonneg_left hp hp0.le]

/-- The coordinate bound used in the pressure extension of AZ Lemma 8.3(d). -/
theorem vecNorm_rpow_le_sum_abs_rpow {d : ℕ} (v : Vec d) {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) :
    vecNorm v ^ p ≤ ∑ i, |v i| ^ p := by
  classical
  have hnorm : vecNorm v ^ p = vecNormSq v ^ (p / 2) := by
    rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast_mul (vecNorm_nonneg v)]
    congr 1
    push_cast
    ring
  have hs (s : Finset (Fin d)) : (∑ i ∈ s, v i ^ 2) ^ (p / 2) ≤ ∑ i ∈ s, |v i| ^ p := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Real.zero_rpow (by positivity : p / 2 ≠ 0), le_refl]
    | @insert i s hi IH =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine (Real.rpow_add_le_add_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity) (by linarith only [hp₂])).trans ?_
      have he : (v i ^ 2) ^ (p / 2) = |v i| ^ p := by
        rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
        congr 1
        push_cast
        ring
      rw [he]
      exact add_le_add le_rfl IH
  rw [hnorm, vecNormSq, vecDot]
  simpa only [pow_two] using hs Finset.univ

private theorem pressure_square_bound {p c γ : ℝ} {h : ℕ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hγ : 0 < γ) (hh : 0 < h) (hr : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ))) :
    p ^ 2 * γ * h ≤ c ^ 2 := by
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hr
  have H := (sq_le_sq₀ (mul_nonneg hp (Real.sqrt_nonneg _)) hc).2 hr
  rwa [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at H

/-- Appendix A with the first choice and the range required by *The multifractal structure*. The
bounds are uniform in the order and the molecular constant enters only after the choice of the range
coefficient. -/
theorem exists_pressure_order_of_constants (d : ℕ) {κ cstar Cd Chom cb : ℝ} (Cex Csl Cbw : ℝ)
    (hκ : 2 / 3 < κ) (hκ1 : κ ≤ 1) (hcstar : 0 < cstar) (hCd : 0 < Cd) (hChom : 8 ≤ Chom) (hcb : 0 < cb) :
    let Cchi := Weighted.chiConstant d
    let Ctr := max (8 * Csl) ((3 : ℝ) ^ Cbw * Cbw)
    -- (Q1)
    ∃ (Cδ cT : ℝ) (CΦ : ℝ → ℝ), 1 ≤ Cδ ∧ 144 * Cex ≤ Cδ ∧ 8 * √8 * Cchi * Ctr * Cex ≤ Cδ ∧
      0 < cT ∧ cT ≤ cb ∧ cT ≤ 1 ∧
    (∀ Ch : ℝ, CΦ Ch = 4 * (1 + Csl * Cchi + 5 * Ch)) ∧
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
      19 * (N : ℝ) + D / 4 + 6 * (M0 + 1) ≤ D ∧ 12 ≤ aStar ∧
    -- (Q5)
    ∀ Cfr : ℝ,
    ∃ (Ct : ℝ) (Mstar : ℕ) (Ccirc : ℝ), 1 ≤ Ct ∧ Cfr ≤ Ct ∧
      Mstar = 2 ^ 14 * N * qstar ∧ 1 ≤ Ccirc ∧ 2 ^ 6 * (Mstar : ℝ) ≤ Ccirc ∧
    ∀ c0 cblk C' : ℝ, 0 < c0 → 0 < cblk → 0 ≤ C' →
    -- (Q6): the range constant
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ c0 ∧ J0 * c ^ 2 ≤ 1 ∧
      256 * (qstar : ℝ) ^ 2 * (j + 1) * c ^ 2 ≤ cblk ∧ C' * c ^ 2 ≤ 1 ∧
    -- (Q6): the threshold
    ∀ γthr hmin M c₁ Cmol : ℝ, 0 < γthr → 0 ≤ M → 0 < c₁ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ γ₀ ≤ γthr ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        γ ≤ Cd ^ (-10 : ℤ) * cstar ^ 10 ∧
        ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
          32 ≤ h ∧ hmin ≤ h ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧
          (∀ p : ℝ, p ^ 2 * γ * h ≤ c ^ 2 → M * γ * (h : ℝ) ^ 2 * (p + h) ≤ c₁) ∧
          Ccirc ^ (N + 1) * exp Estar * (h : ℝ) ^ (Ccirc * N) *
              γ ^ ((N : ℝ) / 4 - Estar * κ / log 3) ≤ γ ^ 10 ∧
          C' * (1 + Cmol) ≤ h ∧
          |log γ| ≤ 2 * h ∧ 1 < 2 * κ * (1 - γ) ∧
          1 / 2 < κ * min (9 / 10) (7 / 8 - γ) ∧
          (3 : ℝ) ^ (-(cH * j * h)) ≤ γ ^ (cH * j * κ) ∧
          γ ^ (cH * j * κ) ≤ √γ ∧
          (3 : ℝ) ^ (2 * sf * Nstar * h) ≤ 3 * γ ^ (-(1 / 64 : ℝ)) ∧
          ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
            p ^ 2 * γ * h ≤ c ^ 2 ∧
            (∀ g : ℝ, g ≤ J0 → p ^ 2 * γ * g ≤ 1) ∧
            (∀ p' : ℝ, 0 ≤ p' → p' ≤ 16 * qstar * p →
              p' ^ 2 * γ * (j + 1) * h ≤ cblk) ∧
            C' * (p ^ 2 * γ * h) ≤ 1 := by
  intro Cchi Ctr
  obtain ⟨Cδ, cT, hδ, hδex, hδtr, hcT, hcTb, hcT1, H⟩ :=
    exists_order_of_constants (3 * Cex) (Cchi / 3) Ctr hκ hcstar hCd hChom hcb
  refine ⟨Cδ, cT, (fun Ch ↦ 4 * (1 + Csl * Cchi + 5 * Ch)), hδ, by linarith only [hδex], by convert hδtr using 1; ring,
    hcT, hcTb, hcT1, fun _ ↦ rfl, ?_⟩
  obtain ⟨cH, J, j, J0, Nstar, sf, s0, aStar, hcH, hcH0, hcH16, hJ1, hJ, hj, hJ0, hNstar,
    hj4, hjJ0, hjcH, hjκ, hsf0, hsf, hs0, hs0sf, haStar, H⟩ := H
  refine ⟨cH, J, j, J0, Nstar, sf, s0, aStar, hcH, hcH0, hcH16, hJ1, hJ, hj, hJ0, hNstar,
    hj4, hjJ0, hjcH, hjκ, hsf0, hsf, hs0, hs0sf, haStar, fun M0 Estar ↦ ?_⟩
  obtain ⟨N, D, qstar, hN1, hNs, hN4, hD, hq, H⟩ := H M0 Estar
  have hD' : (2 : ℝ) ^ 12 * N + 8 * ((M0 : ℝ) + 1) ≤ D := by exact_mod_cast hD
  have hdegree : 19 * (N : ℝ) + D / 4 + 6 * (M0 + 1) ≤ D := by
    norm_num at hD'
    linarith only [hD', Nat.cast_nonneg (α := ℝ) N]
  refine ⟨N, D, qstar, hN1, hNs, hN4, hD, hq, hdegree, by rw [haStar]; norm_num, fun Cfr ↦ ?_⟩
  obtain ⟨Ct, Mstar, Ccirc, hCt, hfr, hM, hCc, hCcM, H⟩ := H Cfr
  refine ⟨Ct, Mstar, Ccirc, hCt, hfr, hM, hCc, hCcM, fun c0 cblk C' hc0 hcblk hC' ↦ ?_⟩
  obtain ⟨c, hc, hc1, hcc0, hJc, hqc, hC'c, H⟩ := H c0 cblk C' hc0 hcblk
  refine ⟨c, hc, hc1, hcc0, hJc, hqc, hC'c, fun γthr hmin M c₁ Cmol hγthr hM hc₁ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ256, hγthr₀, H⟩ := H γthr hmin M c₁ Cmol hγthr hM hc₁
  refine ⟨γ₀, hγ₀, hγ256, hγthr₀, fun γ hγ hγle ↦ ⟨(H γ hγ hγle).1, fun h hh ↦ ?_⟩⟩
  obtain ⟨h32, hmin', h9, horder, hrare, hmol⟩ := (H γ hγ hγle).2 h hh
  have hγmax := hγle.trans hγ256
  have hγ1 : γ ≤ 1 := hγmax.trans (by norm_num)
  have hκ0 : 0 ≤ κ := by linarith only [hκ]
  have hgap : 1 / 2 < κ * min (9 / 10) (7 / 8 - γ) := by
    rw [mul_min_of_nonneg _ _ hκ0, lt_min_iff]
    exact ⟨by linarith only [hκ], by
      have hb := mul_le_mul_of_nonneg_left (sub_le_sub_left hγmax (7 / 8)) hκ0
      linarith only [hκ, hb]⟩
  have hdecay : (3 : ℝ) ^ (-(cH * j * h)) ≤ γ ^ (cH * j * κ) := by
    rw [show -(cH * (j : ℝ) * h) = -(h : ℝ) * (cH * j) by ring,
      show cH * (j : ℝ) * κ = κ * (cH * j) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_mul hγ.le]
    exact Real.rpow_le_rpow (by positivity) (Range.three_rpow_neg_block_length_le hγ hγ1 hh)
      (by positivity)
  have hdecay' : γ ^ (cH * j * κ) ≤ √γ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by linarith only [hjcH])
  have ha : 2 * sf * (Nstar : ℝ) ≤ 1 / 64 := by
    have hN0 : (0 : ℝ) < Nstar := by exact_mod_cast (show 0 < Nstar by omega)
    rw [← one_div, le_div_iff₀ (by positivity)] at hsf
    linarith only [hsf]
  have hforcing : (3 : ℝ) ^ (2 * sf * Nstar * h) ≤ 3 * γ ^ (-(1 / 64 : ℝ)) := by
    refine (three_rpow_mul_block_length_le hγ hγ1 hκ1 hh (by positivity)).trans ?_
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (ha.trans (by norm_num : (1 : ℝ) / 64 ≤ 1))
    rw [Real.rpow_one] at h3
    exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (neg_le_neg ha))
      (Real.rpow_nonneg hγ.le _) (by norm_num)
  refine ⟨h32, hmin', h9, horder, hrare, hmol,
    (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ hh).1.trans
      (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ hh).2,
    Range.one_lt_two_mul_kappa_mul_one_sub hγmax hκ, hgap, hdecay, hdecay', hforcing, fun p hp hr ↦ ?_⟩
  have hp2 := pressure_square_bound (zero_le_one.trans hp) hc.le hγ (by omega) hr
  have hq₀ : (0 : ℝ) ≤ qstar := Nat.cast_nonneg _
  have hx : 0 ≤ p ^ 2 * γ := by positivity
  refine ⟨hp2, fun g hg ↦ ?_, fun p' hp' hp'le ↦ ?_,
    (mul_le_mul_of_nonneg_left hp2 hC').trans hC'c⟩
  · calc
      _ ≤ p ^ 2 * γ * J0 := mul_le_mul_of_nonneg_left hg hx
      _ ≤ (J0 : ℝ) * (p ^ 2 * γ * h) := by
        have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
        rw [show (J0 : ℝ) * (p ^ 2 * γ * h) = (p ^ 2 * γ) * (J0 * h) by ring]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hh1) hx
      _ ≤ 1 := (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg _)).trans hJc
  · have hs := (sq_le_sq₀ hp' (by positivity)).2 hp'le
    calc
      _ ≤ (16 * qstar * p) ^ 2 * γ * (j + 1) * h := by gcongr
      _ = (256 * (qstar : ℝ) ^ 2 * (j + 1)) * (p ^ 2 * γ * h) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans hqc

/-- The order smallness of *The multifractal structure*, Lemma 6.1(v), uniformly for every fixed
nonnegative integral power of the block length. -/
theorem exists_threshold_pressure_moment_order {κ : ℝ} (hκ : 2 / 3 < κ)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ p c : ℝ, 1 ≤ p → 0 ≤ c → c ≤ 1 → p ^ 2 * γ * h ≤ c ^ 2 →
        γ * (h : ℝ) ^ k * (p + h) ≤ ε := by
  obtain ⟨γ₀, hγ₀, hγmax, H⟩ := Range.exists_block_length_threshold hκ 1 one_pos
    ((2 * (k + 1) : ℕ) : ℝ) (lt_min (by positivity : 0 < (ε / 2) ^ 2) (half_pos hε))
  refine ⟨γ₀, hγ₀, hγmax, fun γ hγ hγle h hh p c hp hc hc1 hr ↦ ?_⟩
  obtain ⟨hh1, H⟩ := H γ hγ hγle h hh
  have h2 : γ * (h : ℝ) ^ (2 * (k + 1)) ≤ min ((ε / 2) ^ 2) (ε / 2) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using H
  have hpow2 : (h : ℝ) ^ (k + 1) ≤ (h : ℝ) ^ (2 * (k + 1)) :=
    pow_le_pow_right₀ hh1 (by omega)
  have hc2 : c ^ 2 ≤ 1 := by nlinarith only [sq_nonneg c, mul_nonneg hc (sub_nonneg.mpr hc1), hc1]
  have hpγ : p ^ 2 * γ ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hh1).trans (hr.trans hc2)
  have hfirst : γ * (h : ℝ) ^ k * p ≤ ε / 2 := by
    apply le_of_sq_le_sq _ (half_pos hε).le
    calc
      _ ≤ γ * (h : ℝ) ^ (2 * (k + 1)) := by
        rw [show (γ * (h : ℝ) ^ k * p) ^ 2 =
          (p ^ 2 * γ) * (γ * ((h : ℝ) ^ k) ^ 2) by ring, ← pow_mul]
        exact (mul_le_of_le_one_left (by positivity) hpγ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by omega)) hγ.le)
      _ ≤ _ := h2.trans (min_le_left _ _)
  have hsecond : γ * (h : ℝ) ^ k * h ≤ ε / 2 := by
    rw [mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_left hpow2 hγ.le).trans (h2.trans (min_le_right _ _))
  rw [mul_add]
  linarith only [hfirst, hsecond]

end AnomalousScaling.Constants
