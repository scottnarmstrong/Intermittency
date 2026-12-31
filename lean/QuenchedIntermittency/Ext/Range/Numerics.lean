module

public import AnomalousScaling.Ext.Range.Numerics
import AnomalousScaling.Common.Range.Arithmetic

/-! # Numerical conditions for the quenched range

The scalar bounds of Definition 5.1, including the room for order three and for the homogenization
error at order 120 p_w.
-/

public section

namespace QuenchedIntermittency

open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root Real

/-- After the order coefficients and AZ weight constants have been chosen, one
threshold gives all the numerical bounds in Definition 5.1(i), (iii)–(v),
as well as the block-length power bound in (ii). -/
theorem exists_quenched_window_numerics (d : ℕ) {κ cstar cw cflat C Ch cT csg Csl Cex Cbw Cδ : ℝ}
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar)
    (hcflat : 0 < cflat) (hfc : cflat ≤ cw) (hcw : cw ≤ 1 / 2)
    (hC : 1 ≤ C) (hCh : 0 ≤ Ch) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) (hδ : 144 * Cex ≤ Cδ)
    (H : ℝ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      let pw := cw * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ))
      let pflat := cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ))
      let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
      let θ₁ := thetaOne cT cstar γ h
      max H 32 ≤ (h : ℝ) ∧ γ * (h : ℝ) ^ 9 ≤ 1 ∧ 3 ≤ pflat ∧ pflat ≤ pw ∧
      120 * pw ≤ (C * γ)⁻¹ ∧
      (∀ q ∈ Set.Icc 1 (120 * pw), q ∈ Set.Icc 1 (C * γ)⁻¹) ∧
      CΦ ^ (20 * pw) * exp (-csg * θ₁ ^ 2 / 2) ≤ 1 ∧ exp (Ch * pw * sqrt γ) ≤ 3 / 2 := by
  let L := log (3 / 2 : ℝ)
  have hL : 0 < L := log_pos (by norm_num)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hw₀ : 0 < cw := hcflat.trans_le hfc
  obtain ⟨γa, hγa, Ha⟩ := exists_pressure_tree_numerics (C' := 1) (b' := 1) d
    hκ hcstar hcT hcsg hsl hex hbw one_pos one_pos hδ
  obtain ⟨γb, hγb, -, Hb⟩ := Range.exists_block_length_threshold hκ
    (max (max H 32) ((Ch / L) ^ 2)) one_pos 9
    (show 0 < min 1 ((cflat / 3) ^ 2) from lt_min one_pos (by positivity))
  let γq := ((120 * C)⁻¹ : ℝ) ^ 2
  have hγq : 0 < γq := by dsimp [γq]; positivity
  refine ⟨min γa (min γb γq), ⟨lt_min hγa.1 (lt_min hγb hγq), (min_le_left ..).trans hγa.2⟩, ?_⟩
  intro γ hγ h hh pw pflat CΦ θ₁
  have hg := hγ.1
  obtain ⟨hheight, hsmall⟩ :=
    Hb γ hg (hγ.2.trans ((min_le_right ..).trans (min_le_left ..))) h hh
  have hbounds : max (max H 32) ((Ch / L) ^ 2) ≤ (h : ℝ) := hheight
  have hh32 : (32 : ℝ) ≤ h := (le_max_right H 32).trans ((le_max_left ..).trans hbounds)
  have hh1 : (1 : ℝ) ≤ h := by linarith only [hh32]
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hs : γ * (h : ℝ) ^ 9 ≤ min 1 ((cflat / 3) ^ 2) := by
    simpa only [rpow_one, rpow_ofNat] using hsmall
  have hγh : 0 < γ * (h : ℝ) := by positivity
  have hbase : (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) = (sqrt (γ * h))⁻¹ := by
    rw [rpow_neg hγh.le, sqrt_eq_rpow]
  have hpw : pw = cw / sqrt (γ * h) := by dsimp only [pw]; rw [hbase, div_eq_mul_inv]
  have hpf : pflat = cflat / sqrt (γ * h) := by dsimp only [pflat]; rw [hbase, div_eq_mul_inv]
  have hsqrt : 0 < sqrt (γ * h) := sqrt_pos.2 hγh
  have h3 : 3 ≤ pflat := by
    rw [hpf, le_div_iff₀ hsqrt, ← le_div_iff₀' (by norm_num : (0 : ℝ) < 3)]
    apply (sqrt_le_left (by positivity : 0 ≤ cflat / 3)).2
    exact (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hh1 (show 1 ≤ 9 by decide))
      hg.le).trans (hs.trans (min_le_right ..))
  have hfw : pflat ≤ pw := by
    rw [hpf, hpw]
    exact div_le_div_of_nonneg_right hfc hsqrt.le
  have hγsqrt : sqrt γ ≤ (120 * C)⁻¹ := by
    apply (sqrt_le_left (by positivity : 0 ≤ (120 * C)⁻¹)).2
    exact hγ.2.trans ((min_le_right ..).trans (min_le_right ..))
  have hcancel : pw * sqrt γ = cw / sqrt (h : ℝ) := by
    rw [hpw, sqrt_mul hg.le, div_mul_eq_mul_div, mul_comm (sqrt γ),
      mul_div_mul_right _ _ (sqrt_pos.2 hg).ne']
  have hfactor : pw * sqrt γ ≤ 1 :=
    hcancel.trans_le ((div_le_self hw₀.le (one_le_sqrt.mpr hh1)).trans (hcw.trans (by norm_num)))
  have hq : 120 * pw ≤ (C * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos hC₀ hg)]
    calc
      120 * pw * (C * γ) = (pw * sqrt γ) * (120 * C * sqrt γ) := by
        rw [show (pw * sqrt γ) * (120 * C * sqrt γ) =
          120 * pw * C * (sqrt γ ^ 2) by ring, sq_sqrt hg.le]
        ring
      _ ≤ 1 * (120 * C * (120 * C)⁻¹) := by gcongr
      _ = 1 := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  have hlarge := Ha (p := 2 * pw) (c := 2 * cw) hg (hγ.2.trans (min_le_left ..))
    (by linarith only [h3.trans hfw]) (by positivity) (by linarith only [hcw])
    (by rw [hhR]; dsimp only [pw]; ring_nf; exact le_rfl) hh (ς := 0) le_rfl (by positivity)
  have hΦ : 1 ≤ CΦ := hlarge.2.2.2.2.2.2.1
  have hRare : CΦ ^ (2 * pw) * 2 * exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1 :=
    hlarge.2.2.2.2.2.2.2.1
  have htail : CΦ ^ (20 * pw) * exp (-csg * θ₁ ^ 2 / 2) ≤ 1 := by
    have Hpow := pow_le_pow_left₀ (show 0 ≤ CΦ ^ (2 * pw) * 2 * exp (-(csg * θ₁ ^ 2 / 32)) by positivity) hRare 16
    rw [mul_pow, mul_pow, ← rpow_mul_natCast (zero_le_one.trans hΦ), ← exp_nat_mul] at Hpow
    simp only [one_pow, Nat.cast_ofNat] at Hpow
    calc
      _ ≤ CΦ ^ (2 * pw * 16) * 2 ^ 16 * exp (16 * -(csg * θ₁ ^ 2 / 32)) := by
        rw [show 16 * -(csg * θ₁ ^ 2 / 32) = -csg * θ₁ ^ 2 / 2 by ring]
        exact mul_le_mul_of_nonneg_right
          ((rpow_le_rpow_of_exponent_le hΦ (by linarith only [h3.trans hfw])).trans
            (le_mul_of_one_le_right (by positivity) (by norm_num))) (exp_pos _).le
      _ ≤ 1 := Hpow
  have hcomp : exp (Ch * pw * sqrt γ) ≤ 3 / 2 := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 3 / 2), exp_le_exp, mul_assoc, hcancel]
    have hCh' : Ch / L ≤ sqrt (h : ℝ) :=
      (le_sqrt (by positivity) hh₀.le).2 ((le_max_right ..).trans hbounds)
    have hTop := (div_le_iff₀ hL).mp hCh'
    calc
      _ ≤ Ch * (1 / sqrt (h : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hcw.trans (by norm_num)) (sqrt_nonneg _)) hCh
      _ ≤ L := by
        rw [mul_one_div, div_le_iff₀ (sqrt_pos.2 hh₀), mul_comm]
        exact hTop
  exact ⟨(le_max_left ..).trans hbounds, hs.trans (min_le_left ..), h3, hfw, hq,
    fun _ hq' ↦ ⟨hq'.1, hq'.2.trans hq⟩, htail, hcomp⟩

end QuenchedIntermittency
