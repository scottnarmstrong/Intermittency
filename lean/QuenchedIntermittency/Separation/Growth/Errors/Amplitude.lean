module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Propagation.Law.Scales

/-!
# The relative amplitude of an active shell

The two bounds on `η_j` at the start of Step 2 of Proposition 10.3
(`08-separation.tex:97`).
-/

public section

open Algsuperdiff.Section3 AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Separation

/-- The molecular condition and the fixed difference `l = k + Ls` give the
two stated bounds on the amplitude of the active shell relative to `σ̄_l`. -/
theorem qigrowA_amplitude (d : ℕ) (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ)
    (Ls : ℤ) (hLs : 0 < Ls) (Cmol : ℝ) (hCmol : 0 ≤ Cmol) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n k : ℤ), n + 2 ≤ k + Ls →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ∀ K : ℝ, 0 ≤ K →
      let η := K * (3 : ℝ) ^ (γ * (k : ℝ)) / sigmaBar M (k + Ls)
      (1 / 2 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * (K * Real.sqrt γ) ≤ η ∧
        η ≤ 2 * cstar ^ (-(1 / 2 : ℝ)) * (K * Real.sqrt γ) := by
  obtain ⟨γ₁, C, hγ₁, happrox⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hsmall⟩ := exconv_small_sqrt_mul_log C
  obtain ⟨γ₃, hγ₃, _, hblock⟩ :=
    exconv_blockLength_threshold hκ (1 + 8 * Cmol) (c := 1) one_pos
  let δ : ℝ := Real.log (9 / 8) / ((Ls : ℝ) * Real.log 3)
  have hLs' : 0 < (Ls : ℝ) := by exact_mod_cast hLs
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (mul_pos hLs' hlog)
  refine ⟨min γ₁ (min γ₂ (min γ₃ δ)), lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ hδ)), ?_⟩
  intro γ M hγ hγ₀ hM hR n k hn hmol K hK η
  let l := k + Ls
  let h := (blockLength κ γ : ℝ)
  let σ := sigmaBar M l
  let P (j : ℤ) := Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (j : ℝ))
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hP (j : ℤ) : 0 < P j :=
    mul_pos (mul_pos (Real.sqrt_pos.2 hcstar.1) (inv_pos.mpr (Real.sqrt_pos.2 hγ)))
      (Real.rpow_pos_of_pos three_pos _)
  have hPsq (j : ℤ) : P j ^ 2 = cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (j : ℝ)) := by
    dsimp only [P]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hcstar.1.le, Real.sq_sqrt hγ.le, sq_three_rpow]
    ring_nf
  have hγ₂' : γ ≤ min γ₂ (min γ₃ δ) := hγ₀.trans (min_le_right ..)
  have hγ₃' : γ ≤ min γ₃ δ := hγ₂'.trans (min_le_right ..)
  have hlen : 1 + 8 * Cmol ≤ h := (hblock γ hγ (hγ₃'.trans (min_le_left ..))).1
  have hh : 0 < h := by linarith only [hlen, hCmol]
  have hρ : molecularRatio M.nu γ cstar l ≤ 1 / 8 :=
    (pglaw_molecular_anti M.nu hγ hcstar.1 hn).trans
      (hmol.trans ((div_le_iff₀ hh).2 (by linarith only [hlen])))
  have hν : M.nu ^ 2 ≤ P l ^ 2 / 8 := by
    unfold molecularRatio at hρ
    have hp : 0 < cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ)) :=
      mul_pos hcstar.1 (Real.rpow_pos_of_pos three_pos _)
    have hν' := (le_div_iff₀ hγ).2 ((div_le_iff₀ hp).1 hρ)
    rw [hPsq]
    convert hν' using 1
    field_simp
  have hS : profile M.nu γ cstar l = Real.sqrt (M.nu ^ 2 + P l ^ 2) := by
    rw [profile, hPsq]
  have hSP : P l ≤ profile M.nu γ cstar l ∧
      profile M.nu γ cstar l ≤ (9 / 8 : ℝ) * P l := by
    rw [hS]
    constructor
    · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    · apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [hν, sq_nonneg (P l)]
  have hclose := happrox γ hγ (hγ₀.trans (min_le_left ..)) M hM hR l
  have hclose' := abs_le.mp (hclose.trans (mul_le_mul_of_nonneg_right
    (hsmall γ hγ (hγ₂'.trans (min_le_left ..))) hσ.le))
  have hPmono : P k ≤ P l := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k ≤ l by omega)) hγ.le
  have hf : (3 : ℝ) ^ (γ * (Ls : ℝ)) ≤ 9 / 8 := by
    have hu := (le_div_iff₀ (mul_pos hLs' hlog)).1 (hγ₃'.trans (min_le_right ..) : γ ≤ δ)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9 / 8), Real.rpow_def_of_pos three_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hu, mul_comm (Real.log 3) (γ * (Ls : ℝ))])
  have hPl : P l ≤ (9 / 8 : ℝ) * P k := by
    change _ * (3 : ℝ) ^ (γ * ((k + Ls : ℤ) : ℝ)) ≤ _
    rw [Int.cast_add, mul_add, Real.rpow_add three_pos]
    calc
      _ = (3 : ℝ) ^ (γ * (Ls : ℝ)) * P k := by dsimp only [P]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (hP k).le
  have hlow : P k ≤ 2 * σ := by
    have := hPmono.trans hSP.1
    change -((1 / 3 : ℝ) * σ) ≤ σ - profile M.nu γ cstar l ∧ _ at hclose'
    linarith only [this, hclose'.1, hσ.le]
  have hupp : σ ≤ 2 * P k := by
    have h := hSP.2.trans (mul_le_mul_of_nonneg_left hPl (by norm_num))
    change _ ∧ σ - profile M.nu γ cstar l ≤ (1 / 3 : ℝ) * σ at hclose'
    linarith only [h, hclose'.2, (hP k).le]
  have hkey : K * (3 : ℝ) ^ (γ * (k : ℝ)) =
      (cstar ^ (-(1 / 2 : ℝ)) * (K * Real.sqrt γ)) * P k := by
    rw [Real.rpow_neg hcstar.1.le, ← Real.sqrt_eq_rpow]
    dsimp only [P]
    field_simp [(Real.sqrt_pos.2 hcstar.1).ne', (Real.sqrt_pos.2 hγ).ne']
  have hx : 0 ≤ cstar ^ (-(1 / 2 : ℝ)) * (K * Real.sqrt γ) :=
    mul_nonneg (Real.rpow_nonneg hcstar.1.le _) (mul_nonneg hK (Real.sqrt_nonneg _))
  change _ ≤ K * _ / σ ∧ K * _ / σ ≤ _
  rw [le_div_iff₀ hσ, div_le_iff₀ hσ, hkey]
  constructor
  · have := mul_le_mul_of_nonneg_left hupp hx
    linarith only [this]
  · have := mul_le_mul_of_nonneg_left hlow hx
    linarith only [this]

end QuenchedIntermittency.Separation
