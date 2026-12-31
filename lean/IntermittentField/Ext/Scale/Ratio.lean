module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Heights.Profile
import IntermittentField.Heights.Sigma

/-!
# (e.ex.ratio): ratios of the effective diffusivities (08:11-13), without rotation invariance

Let `σ_l = sigmaBar M l` and `S_l = profile ν γ c* l`. For `γ` small, `|σ_l - S_l| ≤ ε σ_l` with `ε ≤ 1/3`
(`exists_abs_sigmaBar_sub_profile_le`), so `σ_l ≤ 2 · 3^{γ (l - l')} σ_{l'}` for `l' ≤ l` and every `ν > 0`; and
`σ_{l'} ≤ 4 · 3^{-γ (l - l')} σ_l` for `ν ≤ ν₀(l, l') := S⁰_{l'}` (`S_{l'}/S_l → 3^{-γ(l - l')}` as `ν ↓ 0`).
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

private theorem scale_profile_sq {ν γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) (x : ℝ) :
    profile ν γ cstar x ^ 2 = ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * x) := by
  unfold profile
  rw [Real.sq_sqrt (by positivity)]

/-- (e.ex.ratio) for every model with the shell law (no rotation invariance, and any `c* > 0`). -/
theorem scale_ratio (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ l l' : ℤ, l' ≤ l →
        sigmaBar M l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * sigmaBar M l' ∧
        (M.nu ≤ profile 0 γ cstar l' →
          sigmaBar M l' ≤ 4 * (3 : ℝ) ^ (-(γ * ((l : ℝ) - l'))) * sigmaBar M l) := by
  obtain ⟨γ₁, C₀, hγ₁, hbd⟩ := exists_abs_sigmaBar_sub_profile_le d cstar hc
  obtain ⟨δ, hδ, hsm⟩ := exconv_small_sqrt_mul_log |C₀|
  refine ⟨min γ₁ δ, lt_min hγ₁ hδ, fun γ hγ hle M hM l l' hll ↦ ?_⟩
  have hε := hsm γ hγ (hle.trans (min_le_right _ _))
  have hb := hbd γ hγ (hle.trans (min_le_left _ _)) M hM
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  -- `(1 - ε) σ ≤ S ≤ (1 + ε) σ` with `ε = |C₀| √γ |log γ| ≤ 1/3`
  set ε : ℝ := |C₀| * Real.sqrt γ * |Real.log γ| with hεd
  have hsw : ∀ m : ℤ, (1 - ε) * sigmaBar M m ≤ profile M.nu γ cstar m ∧
      profile M.nu γ cstar m ≤ (1 + ε) * sigmaBar M m := fun m ↦ by
    have hCε : C₀ * Real.sqrt γ * |Real.log γ| ≤ ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.sqrt_nonneg _))
        (abs_nonneg _)
    have h1 := abs_le.1 ((hb m).trans (mul_le_mul_of_nonneg_right hCε (hσ m).le))
    constructor <;> nlinarith [h1.1, h1.2]
  have hε0 : 0 ≤ ε := by positivity
  set T : ℝ := (3 : ℝ) ^ (γ * ((l : ℝ) - l')) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num)
    (mul_nonneg hγ.le (sub_nonneg.2 (by exact_mod_cast hll)))
  have hT0 : 0 < T := by positivity
  have hS := fun m : ℤ ↦ profile_pos (ν := M.nu) hγ hc (m : ℝ)
  have hε1 : (1 + ε) ≤ 2 * (1 - ε) := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  refine ⟨?_, fun hν ↦ ?_⟩
  · -- `S_l ≤ T S_{l'}`
    have hSle : profile M.nu γ cstar l ≤ T * profile M.nu γ cstar l' := by
      have h := (log_profile_sub_mem (ν := M.nu) hγ hc (x := (l' : ℝ)) (y := (l : ℝ))
        (by exact_mod_cast hll)).2
      have e : Real.log (profile M.nu γ cstar l) ≤ Real.log (T * profile M.nu γ cstar l') := by
        rw [Real.log_mul hT0.ne' (hS l').ne', hT, Real.log_rpow (by norm_num)]
        nlinarith [h]
      exact (Real.log_le_log_iff (hS l) (mul_pos hT0 (hS l'))).1 e
    have h2 : (1 - ε) * sigmaBar M l ≤ T * ((1 + ε) * sigmaBar M l') :=
      (hsw l).1.trans (hSle.trans (mul_le_mul_of_nonneg_left (hsw l').2 hT0.le))
    have h3 : (1 - ε) * sigmaBar M l ≤ (1 - ε) * (2 * T * sigmaBar M l') := by
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hT0.le (hσ l').le)
      nlinarith [this]
    exact le_of_mul_le_mul_left h3 h1ε
  · set P : ℝ := (3 : ℝ) ^ (2 * γ * (l' : ℝ)) with hP
    have hTT : (3 : ℝ) ^ (2 * γ * (l : ℝ)) = T ^ 2 * P := by
      rw [hT, hP, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have ha : 0 ≤ cstar * γ⁻¹ * P := by positivity
    have hν2 : M.nu ^ 2 ≤ cstar * γ⁻¹ * P := by
      have h0 := (scale_profile_sq (ν := 0) hγ hc (l' : ℝ)).symm ▸
        pow_le_pow_left₀ M.nu_pos.le hν 2
      simpa [hP] using h0
    have hsq : profile M.nu γ cstar l' ^ 2 ≤ (2 * T⁻¹ * profile M.nu γ cstar l) ^ 2 := by
      rw [scale_profile_sq hγ hc, mul_pow, scale_profile_sq hγ hc, hTT, ← hP]
      have hTi : T⁻¹ ^ 2 * T ^ 2 = 1 := by field_simp
      have : (2 * T⁻¹) ^ 2 * (M.nu ^ 2 + cstar * γ⁻¹ * (T ^ 2 * P)) ≥ 4 * (cstar * γ⁻¹ * P) := by
        have : (2 * T⁻¹) ^ 2 * (M.nu ^ 2 + cstar * γ⁻¹ * (T ^ 2 * P)) ≥
            (2 * T⁻¹) ^ 2 * (cstar * γ⁻¹ * (T ^ 2 * P)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg M.nu]) (by positivity)
        nlinarith [this, hTi]
      nlinarith [this]
    have hle2 : profile M.nu γ cstar l' ≤ 2 * T⁻¹ * profile M.nu γ cstar l :=
      le_of_sq_le_sq hsq (by have := hS l; positivity)
    have h2 : (1 - ε) * sigmaBar M l' ≤ 2 * T⁻¹ * ((1 + ε) * sigmaBar M l) :=
      (hsw l').1.trans (hle2.trans (mul_le_mul_of_nonneg_left (hsw l).2 (by positivity)))
    have h3 : (1 - ε) * sigmaBar M l' ≤ (1 - ε) * (4 * T⁻¹ * sigmaBar M l) := by
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg (inv_nonneg.2 hT0.le) (hσ l).le)
      nlinarith [this]
    rw [Real.rpow_neg (by norm_num), ← hT]
    exact le_of_mul_le_mul_left h3 h1ε

end IntermittentField
