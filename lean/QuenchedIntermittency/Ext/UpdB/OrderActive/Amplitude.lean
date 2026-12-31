module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import IntermittentField.Exponents.Conventions.Real

/-! # The amplitude of a shell in an active block

The running diffusivity asymptotic and the finite span of the block give a
uniform upper bound on the normalization in the directional moment.
-/

public section

open Homogenization Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency.OrderActive

/-- After fixing the block length, each normalized shell amplitude is at
most `(1 + s) √γ` at sufficiently small intensity. -/
theorem exists_activeShell_amplitude_le {d : ℕ} {cstar s : ℝ} (hc : 0 < cstar)
    (hs : 0 < s) (hs₁ : s ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
        ∀ (r k : ℤ), k ≤ r + (L : ℤ) →
          (sigmaBar M r)⁻¹ * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) ≤
            (1 + s) * Real.sqrt γ := by
  obtain ⟨C, hC, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨_, _, hdiff⟩ := hdiff cstar hc
  let D := C * cstar⁻¹ ^ 2
  obtain ⟨δ, hδ, hsmall⟩ := IntermittentField.exconv_small_sqrt_mul_log (D / s)
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.2 hL
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let b := Real.log (1 + s / 3) / ((L : ℝ) * Real.log 3)
  have hb : 0 < b := div_pos (Real.log_pos (by linarith)) (mul_pos hL₀ hlog)
  have hgate : 0 < C⁻¹ ^ 10 * cstar ^ 10 := by
    have := zero_lt_one.trans_le hC
    positivity
  refine ⟨min (C⁻¹ ^ 10 * cstar ^ 10) (min δ b),
    lt_min hgate (lt_min hδ hb), fun γ hγ hγ₀ M hM r k hk ↦ ?_⟩
  let σ := sigmaBar M r
  have hσ : 0 < σ := (Annealed.sigmaBar M r).2
  have hsqrt := Real.sqrt_pos.2 hγ
  have happ := (hdiff γ M hM).1 (hγ₀.trans (min_le_left _ _)) r
  have hsmall' : D * Real.sqrt γ * |Real.log γ| ≤ s / 3 := by
    have h := hsmall γ hγ ((hγ₀.trans (min_le_right _ _)).trans (min_le_left _ _))
    have hx : D * Real.sqrt γ * |Real.log γ| / s ≤ 1 / 3 := by
      convert h using 1
      ring
    linarith only [(div_le_iff₀ hs).1 hx]
  let q := Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ))
  have hq : 0 < q := mul_pos (mul_pos (Real.sqrt_pos.2 hc) (inv_pos.mpr hsqrt))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hq₂ : q ^ 2 = cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (r : ℝ)) := by
    dsimp only [q]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hγ.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    push_cast
    ring
  have hfirst : q ≤ (1 + s / 3) * σ := by
    have hab := abs_le.1 (happ.trans (mul_le_mul_of_nonneg_right hsmall' hσ.le))
    have hroot : q ≤ Real.sqrt (M.nu ^ 2 + q ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    rw [hq₂] at hroot
    change -((s / 3) * σ) ≤ σ - _ ∧ _ at hab
    linarith only [hroot, hab.1]
  have hspan : (3 : ℝ) ^ (γ * (L : ℝ)) ≤ 1 + s / 3 := by
    have h := (le_div_iff₀ (mul_pos hL₀ hlog)).1
      ((hγ₀.trans (min_le_right _ _)).trans (min_le_right _ _) : γ ≤ b)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_log (by linarith : 0 < 1 + s / 3)]
    exact Real.exp_le_exp.mpr (by linarith only [h, mul_comm (Real.log 3) (γ * (L : ℝ))])
  have hk' : (k : ℝ) ≤ (r : ℝ) + (L : ℝ) := by exact_mod_cast hk
  have hres : Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ)) ≤
      (1 + s / 3) * (Real.sqrt γ * q) := by
    have hbase := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (mul_le_mul_of_nonneg_left hk' hγ.le)
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3)] at hbase
    refine (mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg _)).trans ?_
    have he : Real.sqrt γ * q = Real.sqrt cstar * (3 : ℝ) ^ (γ * (r : ℝ)) := by
      dsimp only [q]
      field_simp
    rw [he]
    calc
      _ = (3 : ℝ) ^ (γ * (L : ℝ)) * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (r : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hspan (by positivity)
  have hsprod : (1 + s / 3) * (1 + s / 3) ≤ 1 + s := by
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  rw [← div_eq_inv_mul, div_le_iff₀ hσ]
  calc
    _ ≤ (1 + s / 3) * (Real.sqrt γ * q) := hres
    _ ≤ (1 + s / 3) * (Real.sqrt γ * ((1 + s / 3) * σ)) := by gcongr
    _ = ((1 + s / 3) * (1 + s / 3)) * (Real.sqrt γ * σ) := by ring
    _ ≤ _ := by
      rw [mul_assoc (1 + s) _ σ]
      exact mul_le_mul_of_nonneg_right hsprod (mul_nonneg hsqrt.le hσ.le)

end QuenchedIntermittency.OrderActive
