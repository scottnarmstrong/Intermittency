module

public import LagrangianIntermittency.PathMoments.LowerGradient.Moments

import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.PathMoments.LowerGradient.Cases

/-! # The lower bound, Steps 4 and 5 (`sections/09:77-104`)

`ljlowB_lower`: from (e.mp.removed) and (e.mp.jensen) for `Θ_p` to
`c^p 3^{np} e^{A_d(p)H − (1+C_row) h^{−1} A_d(p) B_R(H)} ≤ Θ_p`, for any law `π` of unit slopes.
The constants `cord`, `γ₀`, `C_row`, `H_*` depend on `(d, c_*, κ)`; `c` depends also on the constants
`c_a` of (e.A.two) and `K = 3^d C̄ C_W` of (e.mp.removed), and neither depends on the ceiling `R`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- Steps 4 and 5 of the lower bound (`sections/09:77-104`). Here `n + 2 ≤ m`, `ϱ_{n+2} ≤ R`,
`H = H_m(n)`, `h` is the block length and `Θ` stands for `Θ_p`. The first hypothesis on `Θ` is
(e.mp.removed), `K^{−p/2} 3^{np} E_π[1_{𝒞°}(Q)|𝔹_Qξ|^{p(1−1/h)}]^{h/(h−1)} ≤ Θ`; the second is
(e.mp.jensen), `(c_a/e)^{p/2} 3^{np} e^{pH/2} ≤ Θ`. -/
theorem ljlowB_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cord γ₀ Crow Hstar : ℝ, 0 < cord ∧ cord ≤ 1 / 2 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ 1 ≤ Crow ∧
      1 ≤ Hstar ∧
    ∀ ca K : ℝ, 0 < ca → 0 < K → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ cord * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], (∀ᵐ ξ ∂π, Book.Ch02.vecNorm ξ = 1) →
      let h : ℝ := blockLength κ γ
      let H := height M.nu γ cstar m n
      ∀ Θ : ℝ≥0∞,
        ENNReal.ofReal (K ^ (-(p / 2)) * (3 : ℝ) ^ ((n : ℝ) * p)) *
            (∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n
              (ljlowB_interiorCells d n m) ξ ∂π) ^ (h / (h - 1)) ≤ Θ →
        ENNReal.ofReal ((ca / Real.exp 1) ^ (p / 2) * (3 : ℝ) ^ ((n : ℝ) * p) *
            Real.exp (p * H / 2)) ≤ Θ →
        ENNReal.ofReal (c ^ p * (3 : ℝ) ^ ((n : ℝ) * p) *
            Real.exp (growthExponent d p * H -
              (1 + Crow) / h * growthExponent d p * heightError R H)) ≤ Θ := by
  obtain ⟨cr, γrow, Crow, Hstar, hcr, hcr1, hγrow, hγrow1, hCrow, hHstar, hcols⟩ :=
    ljlowB_columns d hd cstar hcstar κ hκ
  refine ⟨cr / 2, γrow, Crow, max Hstar (max 4 (2 * Crow)), by positivity, by linarith, hγrow,
    hγrow1, hCrow, hHstar.trans (le_max_left _ _), fun ca K hca hK ↦ ?_⟩
  obtain ⟨c, hc, hc1, hcases⟩ := ljlowB_threeCases d hd ca K Crow hca hK (by linarith)
  refine ⟨c, hc, hc1, ?_⟩
  intro R hR γ hγ hγle hh M hM hRot n m hm hn p hp hple π _ hπ h H Θ hrem hjen
  rcases eq_or_ne Θ ⊤ with hΘ | hΘ
  · rw [hΘ]
    exact le_top
  have h1R : (0 : ℝ) < 1 + R := by linarith
  have hh' : max Hstar (max 4 (2 * Crow)) * (1 + R) ≤ h := hh
  have hmax : max Hstar (max 4 (2 * Crow)) ≤ h :=
    (le_mul_of_one_le_right (le_trans (by linarith) (le_max_left _ _))
      (le_add_of_nonneg_right hR)).trans hh'
  have h4 : 4 ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
  have hh0 : 0 < h := by linarith
  have hHs : Hstar * (1 + R) ≤ h :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h1R.le).trans hh'
  have h2C : 2 * Crow * (1 + R) ≤ h :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h1R.le).trans hh'
  -- the height
  have hHN : H ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 :=
    (exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, by linarith⟩ M.nu M.nu_pos.le n m
      (by omega)).2.2
  have hH : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hB : H ≤ heightError R H :=
    le_min (le_mul_of_one_le_left hH (le_add_of_nonneg_right hR))
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
  have hCB : Crow / h * heightError R H ≤ H / 2 := by
    have h1 : heightError R H ≤ (1 + R) * H := min_le_left _ _
    rw [div_mul_eq_mul_div, div_le_iff₀ hh0]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Crow by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2C hH
    linear_combination h2 + h3 / 2
  -- the range of orders
  have hγh : 0 < γ * h := mul_pos hγ hh0
  have hps : p * Real.sqrt (γ * h) ≤ cr / 2 := by
    have e : (γ * h) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (γ * h))⁻¹ := by
      rw [Real.rpow_neg hγh.le, Real.sqrt_eq_rpow]
    have : p ≤ cr / 2 * (Real.sqrt (γ * h))⁻¹ := e ▸ hple
    rwa [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hγh)] at this
  have hpγ : p * Real.sqrt γ ≤ 1 := by
    have : Real.sqrt γ ≤ Real.sqrt (γ * h) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hγ.le (by linarith))
    exact (mul_le_mul_of_nonneg_left this (by linarith)).trans (hps.trans (by linarith))
  have hpγh : p ^ 2 * γ * h ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ p) (Real.sqrt_nonneg _))
      (hps.trans (by linarith : cr / 2 ≤ 1 / 2)) 2
    rw [mul_pow, Real.sq_sqrt hγh.le] at h1
    linear_combination h1
  have hpcr : p ≤ cr * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hple.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hγh.le _))
  have hθ1 : 1 - 1 / h ≤ 1 := sub_le_self _ (by positivity)
  have hp0p : p * (1 - 1 / h) ≤ p := mul_le_of_le_one_right (by linarith) hθ1
  have hh1 : (0 : ℝ) < h - 1 := by linarith
  have hh'0 : 0 < h / (h - 1) := div_pos hh0 hh1
  -- finiteness
  have hcol := hcols R hR γ hγ hγle hHs M hM hRot n hn
  have hup := (hcol p hp hpcr m hm π hπ).2
  have hΦfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have ha : 0 < K ^ (-(p / 2)) * (3 : ℝ) ^ ((n : ℝ) * p) :=
    mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hΨfin : ∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n
      (ljlowB_interiorCells d n m) ξ ∂π ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos hh'0, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne',
      top_le_iff] at hrem
    exact hΘ hrem
  have hrem' := ENNReal.toReal_mono hΘ hrem
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← ENNReal.toReal_rpow] at hrem'
  have hjen' := ENNReal.toReal_mono hΘ hjen
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hca.le
    (Real.exp_pos _).le) _) (Real.rpow_nonneg (by norm_num) _)) (Real.exp_pos _).le)] at hjen'
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine hcases h p γ H (heightError R H) ((m : ℝ) - n - 2) n Θ.toReal
    (∫⁻ ξ, ljlowB_columnMoment M p m n Set.univ ξ ∂π).toReal
    (∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n Set.univ ξ ∂π).toReal
    (∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n (ljlowB_interiorCells d n m) ξ ∂π).toReal
    h4 hp hH hB hγ.le hpγ hpγh hHN hCB ENNReal.toReal_nonneg (fun hp0 ↦ ?_) hrem' hjen'
  have h0 := hcol _ hp0 (hp0p.trans hpcr) m hm π hπ
  have h0fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0.2
  refine ⟨ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    (Real.exp_pos _).le) hup, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal h0fin).1 h0.1
  · have hρ : 0 ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (-((m : ℝ) - n - 2)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
    have hsplit := ljlowB_columnMoment_le_add M hm (ljlowB_interiorCells d n m) (p := p) hρ
      (ljlowB_ncard_diff_interiorCells_le hm) (show 1 < h by linarith) π
    have hθ : 0 ≤ 1 - 1 / h := by
      rw [sub_nonneg, div_le_one hh0]
      linarith
    have hfin2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
      (2 * (d : ℝ) * (3 : ℝ) ^ (-((m : ℝ) - n - 2))) ^ (1 / h)))
      (ENNReal.rpow_ne_top_of_nonneg hθ hΦfin)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hΨfin, hfin2⟩) hsplit
    rwa [ENNReal.toReal_add hΨfin hfin2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hρ _), ← ENNReal.toReal_rpow] at this

end LagrangianIntermittency.PathMoments
