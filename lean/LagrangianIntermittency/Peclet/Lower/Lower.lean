module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.Defs.pecletNumber

import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le
import LagrangianIntermittency.Peclet.Lower.Growth
import LagrangianIntermittency.Peclet.Lower.Peclet
import LagrangianIntermittency.Similarity.ESS.Cells

/-! # The lower bound of Theorem 3.13 for the cell structure function (`sections/05:59-74`)

For `Pe_m ≥ 4` there is a scale `n` with `n + 2 ≤ m` such that, for every unit vector `e'`,
`𝒮_p(m;n) ≥ c_{γ,p} Pe_m^{A_d(p)(1 - C₁/h)}` with `c_{γ,p} = (3/4)^p e^{-2C₁ p √γ} (3√h)^{-A_d(p)}`:
the cell scale of Step 1 when `m ≥ n + 2` (AZ's Theorem 1.3 and Proposition 3.8(c)), and `n = m - 2`
(AZ's Proposition 3.8(b)) otherwise. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- `C √γ |log γ| ≤ 1/2` for small `γ`. -/
theorem lipec_small_sqrt_mul_log (C : ℝ) :
    ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' → C * Real.sqrt γ * |Real.log γ| ≤ 1 / 2 := by
  have hc := Real.continuous_mul_log.continuousAt (x := 0)
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hc (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨(δ / 2) ^ 2, by positivity, fun γ hγ hle ↦ ?_⟩
  have hs : Real.sqrt γ < δ := by
    rw [Real.sqrt_lt' hδ]; nlinarith
  have h1 := H (x := Real.sqrt γ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hs)
  simp only [Real.dist_eq, sub_zero, Real.log_zero, mul_zero] at h1
  have hlog : Real.log γ = 2 * Real.log (Real.sqrt γ) := by
    rw [Real.log_sqrt hγ.le]; ring
  have h2 : Real.sqrt γ * |Real.log γ| = 2 * |Real.sqrt γ * Real.log (Real.sqrt γ)| := by
    rw [hlog, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg γ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  calc C * Real.sqrt γ * |Real.log γ| = C * (Real.sqrt γ * |Real.log γ|) := by ring
    _ ≤ |C| * (Real.sqrt γ * |Real.log γ|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = |C| * (2 * |Real.sqrt γ * Real.log (Real.sqrt γ)|) := by rw [h2]
    _ ≤ |C| * (2 * (1 / (4 * (|C| + 1)))) := by gcongr
    _ ≤ 1 / 2 := by
      rw [mul_div_assoc', mul_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg C]

/-- `Pe^a ≤ (3√h)^A` when `Pe ≤ 3√h`, `0 ≤ a ≤ A`. -/
private theorem lipec_pow_le {Pe s a A : ℝ} (hPe : 0 ≤ Pe) (hs : 1 ≤ s) (h1 : Pe ≤ s) (ha : 0 ≤ a)
    (haA : a ≤ A) : Pe ^ a ≤ s ^ A :=
  (Real.rpow_le_rpow hPe h1 ha).trans (Real.rpow_le_rpow_of_exponent_le hs haA)

/-- The lower bound for the cell structure function, in terms of `Pe_m` (`sections/05:69-74`). -/
theorem lipec_lower_structureFn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C₁ γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₁ ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp : ℝ, 0 < cγp ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m → ∃ (n : ℤ) (hl : n + 2 ≤ m), ∀ e' : Vec d,
      Book.Ch02.vecNorm e' = 1 →
      ENNReal.ofReal (cγp * pecletNumber M m ^ (growthExponent d p * (1 - C₁ / blockLength κ γ))) ≤
        structureFn M e' p m n hl := by
  obtain ⟨c, C₁, γ₀, hc0, hc1, hC₁, hγ₀, hγ₀1, HG⟩ :=
    lipec_structureFn_lower d hd cstar hcstar κ ⟨hκ.1, hκ.2⟩ 1 zero_le_one
  obtain ⟨γA, hγA, HF⟩ := exconv_face d hd cstar hcstar
  obtain ⟨γS, C₃, hγS, HS⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  obtain ⟨γT, hγT, HT⟩ := lipec_small_sqrt_mul_log C₃
  obtain ⟨γB, hγB, HB⟩ := lipec_le_blockLength hκ.1 (max 3 C₁)
  refine ⟨c, C₁, min (min (min γ₀ γA) (min γS γT)) γB, hc0, hc1, hC₁,
    lt_min (lt_min (lt_min hγ₀ hγA) (lt_min hγS hγT)) hγB,
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hγ₀1, ?_⟩
  intro γ hγ hγle p hp hpc
  have hγ0 : γ ≤ γ₀ := ((hγle.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hγA' : γ ≤ γA := ((hγle.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγS' : γ ≤ γS := ((hγle.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγT' : γ ≤ γT := ((hγle.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγB' : γ ≤ γB := hγle.trans (min_le_right _ _)
  have hh := HB γ hγ hγB'
  set h : ℝ := (blockLength κ γ : ℝ) with hhdef
  have hh3 : 3 ≤ h := (le_max_left _ _).trans hh
  have hhC : C₁ ≤ h := (le_max_right _ _).trans hh
  have hh0 : 0 < h := by linarith
  have hsh : 1 ≤ 3 * Real.sqrt h := by
    have : (1 : ℝ) ≤ Real.sqrt h := by rw [Real.one_le_sqrt]; linarith
    linarith
  set A := growthExponent d p with hAdef
  have hA : 0 ≤ A := by have := ESS.half_le_growthExponent (d := d) hp; linarith
  set a := A * (1 - C₁ / h) with hadef
  have ha0 : 0 ≤ a := mul_nonneg hA (by rw [sub_nonneg, div_le_one hh0]; exact hhC)
  have haA : a ≤ A := by
    have : 0 ≤ C₁ / h := by positivity
    nlinarith
  refine ⟨(3 / 4) ^ p * Real.exp (-(2 * C₁ * p * Real.sqrt γ)) * (3 * Real.sqrt h) ^ (-A), by positivity, ?_⟩
  intro M hM hrot m hPe
  have hν := M.nu_pos
  have hσpos : 0 < sigmaBar M m := by
    have : 4 * M.nu ≤ sigmaBar M m := by
      have := (le_div_iff₀ hν).1 hPe
      exact this
    linarith
  have hσ : |sigmaBar M m - profile M.nu γ cstar m| ≤ sigmaBar M m / 2 := by
    refine (HS γ hγ hγS' M hM hrot m).trans ?_
    have := HT γ hγ hγT'
    nlinarith
  obtain ⟨-, -, hlo, hup⟩ := lipec_peclet_bounds M m hγ (hγ0.trans hγ₀1) hcstar.1 hh3 hσ hPe
  set n := lipec_cellScale M.nu γ cstar h with hn
  have hPe0 : 0 ≤ pecletNumber M m := by linarith
  have h34 : (3 / 4 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hexp : Real.exp (-(2 * C₁ * p * Real.sqrt γ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * C₁ * p * Real.sqrt γ := by
      have := Real.sqrt_nonneg γ; positivity
    linarith
  rcases le_or_gt (n + 2) m with hl | hl
  · refine ⟨n, hl, fun e' he' ↦ ?_⟩
    have hmol := (lipec_cellScale_spec hν hγ hcstar.1 hh0).1
    have key := HG γ hγ hγ0 p hp hpc M hM hrot n hmol e' he' m hl
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    have hx0 : 0 ≤ γ * ((m : ℝ) - n - 2) := by
      have : ((n + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hl
      push_cast at this
      exact mul_nonneg hγ.le (by linarith)
    have hs0 : 0 < 3 * Real.sqrt h := by linarith
    have h1 : pecletNumber M m / (3 * Real.sqrt h) ≤ (3 : ℝ) ^ (γ * ((m : ℝ) - n - 2)) := by
      rw [div_le_iff₀ hs0]; linarith
    have h2 : (pecletNumber M m / (3 * Real.sqrt h)) ^ a ≤ ((3 : ℝ) ^ (γ * ((m : ℝ) - n - 2))) ^ a :=
      Real.rpow_le_rpow (by positivity) h1 ha0
    have h3 : ((3 : ℝ) ^ (γ * ((m : ℝ) - n - 2))) ^ a * Real.exp (-(2 * C₁ * p * Real.sqrt γ)) =
        Real.exp (Real.log 3 * A * γ * (↑m - (↑n + 2)) * (1 - C₁ / h) - 2 * C₁ * p * Real.sqrt γ) := by
      rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 1
      rw [hadef]; ring
    have h4 : (3 * Real.sqrt h) ^ (-A) ≤ (3 * Real.sqrt h) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le hsh (by linarith)
    rw [← h3]
    calc _ ≤ 1 * Real.exp (-(2 * C₁ * p * Real.sqrt γ)) * (3 * Real.sqrt h) ^ (-a) * pecletNumber M m ^ a := by
          gcongr
      _ = (pecletNumber M m / (3 * Real.sqrt h)) ^ a * Real.exp (-(2 * C₁ * p * Real.sqrt γ)) := by
          rw [Real.div_rpow hPe0 hs0.le, Real.rpow_neg hs0.le]; ring
      _ ≤ _ := by gcongr
  · refine ⟨m - 2, by omega, fun e' he' ↦ ?_⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((HF γ hγ hγA' M hM hrot e' he' p hp).1 m (m - 2) (by omega))
    have hx : (3 : ℝ) ^ (γ * ((m : ℝ) - n - 2)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have : ((m : ℤ) : ℝ) + 1 ≤ ((n + 2 : ℤ) : ℝ) := by exact_mod_cast hl
      push_cast at this
      nlinarith
    have hPe3 : pecletNumber M m ≤ 3 * Real.sqrt h := by
      calc _ ≤ _ := hup
        _ ≤ 3 * Real.sqrt h * 1 := by gcongr
        _ = _ := mul_one _
    have h5 := lipec_pow_le hPe0 hsh hPe3 ha0 haA
    have h6 : (3 * Real.sqrt h) ^ (-A) * (3 * Real.sqrt h) ^ A = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    have h7 : (3 * Real.sqrt h) ^ (-A) * pecletNumber M m ^ a ≤ 1 := by
      calc _ ≤ (3 * Real.sqrt h) ^ (-A) * (3 * Real.sqrt h) ^ A :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 1 := h6
    have h8 : (3 / 4 : ℝ) ^ p * Real.exp (-(2 * C₁ * p * Real.sqrt γ)) ≤ (3 / 4) ^ p :=
      mul_le_of_le_one_right (by positivity) hexp
    calc _ = ((3 / 4 : ℝ) ^ p * Real.exp (-(2 * C₁ * p * Real.sqrt γ))) *
          ((3 * Real.sqrt h) ^ (-A) * pecletNumber M m ^ a) := by ring
      _ ≤ (3 / 4 : ℝ) ^ p * 1 := mul_le_mul h8 h7 (by positivity) (by positivity)
      _ = _ := mul_one _

end LagrangianIntermittency.Peclet
