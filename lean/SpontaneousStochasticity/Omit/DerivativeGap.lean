module

public import SpontaneousStochasticity.Omit.WidthGap
public import SpontaneousStochasticity.Blocks.DerivativeMoments

/-! # Upper-shell derivative moments at the two omission scales -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Interfaces.Omit
open scoped ENNReal

/-- Both omission boxes fit below the first retained upper shell and within the block. -/
theorem omission_scale_admissibility (d : ℕ) {Chom eps gamma c1 : ℝ} (hChom : 1 ≤ Chom)
    (hg : 0 < gamma) (hg₁ : gamma ≤ 1) (hc1 : c1 ≤ 1) (m : ℤ)
    (hh : (omissionLowerWidth d Chom eps gamma : ℝ) ≤
      (Blocks.blockWidth c1 gamma : ℝ) / 4) :
    let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    let h := Blocks.blockWidth c1 gamma
    0 ≤ h₀ ∧ h₀ < h ∧ (h : ℝ) ≤ gamma⁻¹ ∧ n₂ + 2 ≤ m + h₀ ∧
      m ≤ m + omissionFirstWidth Chom eps ∧ m + omissionFirstWidth Chom eps ≤ n₂ := by
  intro n₂ h₀ h
  have hc : 0 ≤ Chom := zero_le_one.trans hChom
  have hfirst : 4 ≤ omissionFirstWidth Chom eps := by
    have hceil : 0 ≤ ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ := by
      exact_mod_cast (show (0 : ℝ) ≤ (⌈2 * Chom * |Real.log (eps ^ 2)|⌉ : ℤ) from
        (by positivity : 0 ≤ 2 * Chom * |Real.log (eps ^ 2)|).trans (Int.le_ceil _))
    exact add_le_add (hceil.trans (le_max_left _ _)) le_rfl
  have hsecond : 0 ≤ ⌈Real.log gamma⁻¹ / Real.log 3⌉ := by
    have hc : 0 ≤ Real.log gamma⁻¹ / Real.log 3 := by
      rw [Real.log_inv]
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hg.le hg₁)) (by positivity)
    exact_mod_cast (hc.trans (Int.le_ceil _))
  have hdepth : 4 ≤ n₂ - m := by dsimp [n₂]; omega
  have h₀_eq : h₀ = ((d : ℤ) + 2) * (n₂ - m) + 2 := by
    dsimp only [h₀, omissionLowerWidth, n₂]
    ring
  have h₀_ge : n₂ - m + 2 ≤ h₀ := by
    rw [h₀_eq]
    exact add_le_add (le_mul_of_one_le_left (by omega) (by omega)) le_rfl
  have h₀_pos : 0 < (h₀ : ℝ) := by
    exact_mod_cast (show 0 < h₀ by omega)
  have h₀_lt_h : h₀ < h := by
    exact_mod_cast (show (h₀ : ℝ) < (h : ℝ) by linarith only [hh, h₀_pos])
  have hsqrt : 0 < Real.sqrt gamma := Real.sqrt_pos.mpr hg
  have hgamma_sqrt : gamma ≤ Real.sqrt gamma := by
    have hsq₁ : Real.sqrt gamma ≤ 1 := (Real.sqrt_le_one).2 hg₁
    calc
      gamma = Real.sqrt gamma * Real.sqrt gamma := (Real.mul_self_sqrt hg.le).symm
      _ ≤ Real.sqrt gamma * 1 := mul_le_mul_of_nonneg_left hsq₁ hsqrt.le
      _ = _ := mul_one _
  have hfloor : (h : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ := Int.floor_le _
  have hbig : (h : ℝ) ≤ gamma⁻¹ :=
    hfloor.trans ((mul_le_mul_of_nonneg_right hc1 (inv_nonneg.mpr hsqrt.le)).trans
      (by rw [one_mul]; exact inv_anti₀ hg hgamma_sqrt))
  exact ⟨by omega, h₀_lt_h, hbig, by omega, by omega, by dsimp [n₂]; omega⟩

/-- The gap gives the derivative factor ε²γ^(5/2) in
`sections/05-contraction.tex:211`, using the actual upper-shell band.
The estimate also applies on the larger expansion cube. -/
theorem exists_omission_upper_derivative_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (Chom eps gamma c1 : ℝ), isOmissionHomogenizationConstant d Chom →
        eps ∈ Set.Ioc 0 (1 / 2) → 0 < gamma → gamma ≤ gamma0 → c1 ≤ 1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ),
          let h := Blocks.blockWidth c1 gamma
          let h₀ := omissionLowerWidth d Chom eps gamma
          let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
          (h₀ : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (ell : ℤ), ell ≤ n₂ + 2 → ∀ (z : Vec d) (p : ℝ), 1 ≤ p →
              MemLp (fun j => Blocks.blockDerivativeSize ell z
                (Blocks.normalizedUpperBlock P hP nu m h h₀ j)) (ENNReal.ofReal p) P.toMeasure ∧
              eLpNorm (fun j => Blocks.blockDerivativeSize ell z
                (Blocks.normalizedUpperBlock P hP nu m h h₀ j)) (ENNReal.ofReal p) P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt p * eps ^ 2 * gamma ^ (5 / 2 : ℝ)) := by
  obtain ⟨gamma0, C, hg0, hg032, hC, hbound⟩ := Blocks.normalized_upperBlock_derivative_moment d cstar hcstar
  refine ⟨gamma0, C, hg0, hg032, hC, ?_⟩
  intro Chom eps gamma c1 hChom heps hg hgsmall hc1 P hP nu m h h₀ n₂ hh ell hell z p hp
  have hg₁ : gamma ≤ 1 := hgsmall.trans (hg032.trans (by norm_num))
  obtain ⟨h₀nn, h₀lt, hb, hceil, _, _⟩ := omission_scale_admissibility d hChom.1 hg hg₁ hc1 m hh
  have hmoment := hbound gamma hg hgsmall P hP nu m h₀ h ell h₀nn h₀lt hb
    (hell.trans (hceil.trans (le_add_of_nonneg_right zero_le_one))) z p hp
  have hgap := (omission_width_gap d Chom heps.1 hg m).2
  have hdecay : (3 : ℝ) ^ (ell - m - h₀) ≤ eps ^ (2 : ℕ) * gamma ^ (2 : ℕ) := by
    have heps₁ : eps ≤ 1 := heps.2.trans (by norm_num)
    calc
      _ ≤ (3 : ℝ) ^ (n₂ + 2 - m - h₀) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ eps ^ (8 * (d + 1)) * gamma ^ (d + 1) := hgap
      _ ≤ _ := mul_le_mul
        (pow_le_pow_of_le_one heps.1.le heps₁ (by omega))
        (pow_le_pow_of_le_one hg.le hg₁ (by omega))
        (pow_nonneg hg.le _) (pow_nonneg heps.1.le _)
  have hlast := hmoment.trans (ENNReal.ofReal_le_ofReal (calc
    C * Real.sqrt (p * gamma) * (3 : ℝ) ^ (ell - m - h₀) ≤
        C * Real.sqrt (p * gamma) * (eps ^ (2 : ℕ) * gamma ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hdecay (mul_nonneg hC.le (Real.sqrt_nonneg _))
    _ = C * Real.sqrt p * eps ^ (2 : ℕ) * gamma ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_mul (zero_lt_one.trans_le hp).le,
        show (5 / 2 : ℝ) = 1 / 2 + (2 : ℝ) by norm_num,
        Real.rpow_add hg, Real.rpow_two, ← Real.sqrt_eq_rpow]
      ring))
  exact ⟨hlast.trans_lt ENNReal.ofReal_lt_top, hlast⟩

end SpontaneousStochasticity.Omit
