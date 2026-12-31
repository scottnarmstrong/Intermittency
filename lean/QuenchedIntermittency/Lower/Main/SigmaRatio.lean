module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Root.Defs.Sigma
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le

/-! # The diffusivities at two scales

`05-lower.tex:42`: for small `γ`, `σ̄_l ≤ 2 σ̄_{l'}` for `l ≤ l'`, and under the molecular condition
`ϱ_l ≤ C_mol` the ratio `σ̄_m/σ̄_l` is at least `(2 √(1+C_mol))⁻¹ 3^{γ(m-l)}`, through the profile
`S` of `abs_sigmaBar_sub_profile_le`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- Monotonicity up to the factor two and the growth of `σ̄` at the rate `3^γ` per scale from the
molecular condition. -/
theorem qilowC_sigma_scales (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → (∀ l l' : ℤ, l ≤ l' → sigmaBar M l ≤ 2 * sigmaBar M l') ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∀ l m : ℤ, l ≤ m → molecularRatio M.nu γ cstar l ≤ Cmol →
        1 / (2 * Real.sqrt (1 + Cmol)) * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) * sigmaBar M l ≤
          sigmaBar M m := by
  obtain ⟨γ₁, C, hγ₁, hbd⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  obtain ⟨δ, hδ, hsm⟩ := exconv_small_sqrt_mul_log |C|
  obtain ⟨_, γ₂, -, hγ₂, hroot⟩ := Root.sigmaBar_root_bounds d hcstar.1
  refine ⟨min γ₁ (min δ γ₂), lt_min hγ₁ (lt_min hδ hγ₂), fun γ hγ hle M hM hR ↦ ⟨fun l l' hll ↦ ?_, ?_⟩⟩
  · exact (hroot M hM.2.1 (hM.1 ▸ hle.trans ((min_le_right ..).trans (min_le_right ..))) l l' hll).2.1
  intro Cmol hCmol l m hlm hmol
  have hc := hcstar.1
  have hb := hbd γ hγ (hle.trans (min_le_left ..)) M hM hR
  have hε := hsm γ hγ (hle.trans ((min_le_right ..).trans (min_le_left ..)))
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hCε : C * Real.sqrt γ * |Real.log γ| ≤ 1 / 3 :=
    le_trans (by gcongr; exact le_abs_self C) hε
  have hSw : ∀ m : ℤ, 2 / 3 * sigmaBar M m ≤ profile M.nu γ cstar m ∧
      profile M.nu γ cstar m ≤ 4 / 3 * sigmaBar M m := fun m ↦ by
    have h := abs_le.1 ((hb m).trans (mul_le_mul_of_nonneg_right hCε (hσ m).le))
    constructor <;> linarith only [h.1, h.2]
  have hsq (x : ℝ) : profile M.nu γ cstar x ^ 2 = M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * x) := by
    unfold profile
    rw [Real.sq_sqrt (by positivity)]
  set T : ℝ := (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) with hT
  have hT0 : 0 < T := by positivity
  have hT2 : T ^ 2 * (3 : ℝ) ^ (2 * γ * (l : ℝ)) = (3 : ℝ) ^ (2 * γ * (m : ℝ)) := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_three, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have hν : M.nu ^ 2 ≤ Cmol * (cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := by
    have h := (div_le_iff₀ (by positivity)).1 hmol
    rw [← sub_nonneg] at h ⊢
    have : Cmol * (cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) - M.nu ^ 2 =
        (Cmol * (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))) - M.nu ^ 2 * γ) / γ := by field_simp
    rw [this]
    exact div_nonneg h hγ.le
  set s := Real.sqrt (1 + Cmol) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith only [hCmol])
  have hs2 : s ^ 2 = 1 + Cmol := Real.sq_sqrt (by linarith only [hCmol])
  have hE : 0 ≤ cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by positivity
  have hkey : T * profile M.nu γ cstar l ≤ s * profile M.nu γ cstar m := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hs0.le (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, hsq, hsq, hs2, ← hT2]
    nlinarith only [mul_le_mul_of_nonneg_left hν (sq_nonneg T), hE, hT0,
      mul_nonneg (by linarith only [hCmol] : 0 ≤ 1 + Cmol) (sq_nonneg M.nu)]
  have h1 : 1 / (2 * s) * T * sigmaBar M l ≤ 1 / (2 * s) * T * (3 / 2 * profile M.nu γ cstar l) :=
    mul_le_mul_of_nonneg_left (by linarith only [(hSw l).1]) (by positivity)
  have h3 : 3 / (4 * s) * (T * profile M.nu γ cstar l) ≤ 3 / (4 * s) * (s * profile M.nu γ cstar m) :=
    mul_le_mul_of_nonneg_left hkey (by positivity)
  have h2 : 1 / (2 * s) * T * (3 / 2 * profile M.nu γ cstar l) =
      3 / (4 * s) * (T * profile M.nu γ cstar l) := by field_simp; ring
  have h4 : 3 / (4 * s) * (s * profile M.nu γ cstar m) = 3 / 4 * profile M.nu γ cstar m := by
    field_simp
  linarith only [h1, h2, h3, h4, (hSw m).2]

end QuenchedIntermittency
