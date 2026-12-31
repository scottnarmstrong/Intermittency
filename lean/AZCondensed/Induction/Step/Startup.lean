module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.ladderScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Startup on the scale ladder -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Induction

noncomputable section

variable (d J : ℕ) (cstar : ℝ)

variable (startup : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
          C * p * Real.sqrt γ)

private theorem startup_ladder_offset {γ : ℝ} {n g₀ : ℤ}
    (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    (i : ℕ) (hi : i < 3 * J) :
    0 ≤ ladderScale g₀ (blockLength γ) i - n - 2 ∧
    ladderScale g₀ (blockLength γ) i - n - 2 ≤ 3 * (J : ℤ) * blockLength γ := by
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hi' : (i : ℤ) + 1 ≤ 3 * (J : ℤ) := by exact_mod_cast (show i + 1 ≤ 3 * J by omega)
  have hm := mul_le_mul_of_nonneg_right hi' hh
  rw [add_mul, one_mul] at hm
  have hnon := mul_nonneg (show (0 : ℤ) ≤ i by positivity) hh
  unfold ladderScale
  omega

include startup in
/-- Equation (9.2). The first three J rungs satisfy the startup logarithmic estimate. -/
theorem startup_ladder_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ i : ℕ, i < 3 * J →
      let m := ladderScale g₀ (blockLength γ) i
      let S := observationMoment M n e' obs p m 0
      0 < S ∧ S < ⊤ ∧
      |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
        C * p * Real.sqrt γ := by
  obtain ⟨C₀, hC₀, hs⟩ := startup
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγC₀, hs⟩ := hs lam hlam
  refine ⟨C, γ₀, hC, hγ₀, hγC₀, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n hρ e' he' obs g₀ hg₀ hg₁ i hi m S
  obtain ⟨hlo, hhi⟩ := startup_ladder_offset J hg₀ hg₁ i hi
  let a := (m - n - 2).toNat
  have ha : (a : ℤ) = m - n - 2 := Int.toNat_of_nonneg hlo
  have ham : n + 2 + (a : ℤ) = m := by omega
  have hag : (a : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := ha ▸ hhi
  have h := hs γ hγ hγmax p hp hr M hM hR n e' he' obs a hag hρ
  dsimp only at h
  rw [ham] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have haR : (a : ℝ) = (m : ℝ) - n - 2 := by exact_mod_cast ha
  simpa only [haR] using h.2.2

include startup in
/-- Lemma 9.1 (startup reference). The reference moment is bounded relative to the first rung. -/
theorem startup_reference_of_inputs (hJ : 64 ≤ J) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      let S := fun m ↦ observationMoment M n e' obs p m 0
      Real.log ((S (n + 2)).toReal / (S g₀).toReal) ≤ C * p * Real.sqrt γ := by
  obtain ⟨C₀, hC₀, hs⟩ := startup
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγC₀, hs⟩ := hs lam hlam
  refine ⟨2 * C, γ₀, by linarith, hγ₀, hγC₀, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n hρ e' he' obs g₀ hg₀ hg₁ S
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hJ' : (0 : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := by positivity
  have h := hs γ hγ hγmax p hp hr M hM hR n e' he' obs 0 (by simpa using hJ') hρ
  simp only [Nat.cast_zero, add_zero, mul_zero, sub_zero] at h
  have ha := startup_ladder_offset J hg₀ hg₁ 0 (by omega)
  simp only [ladderScale, Nat.cast_zero, zero_mul, add_zero] at ha
  let a := (g₀ - n - 2).toNat
  have haZ : (a : ℤ) = g₀ - n - 2 := Int.toNat_of_nonneg ha.1
  have ham : n + 2 + (a : ℤ) = g₀ := by omega
  have hag : (a : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := haZ ▸ ha.2
  have h' := hs γ hγ hγmax p hp hr M hM hR n e' he' obs a hag hρ
  dsimp only at h'
  rw [ham] at h'
  have hpos : 0 < (S (n + 2)).toReal := ENNReal.toReal_pos_iff.mpr ⟨h.1, h.2.1⟩
  have hpos' : 0 < (S g₀).toReal := ENNReal.toReal_pos_iff.mpr ⟨h'.1, h'.2.1⟩
  rw [Real.log_div hpos.ne' hpos'.ne']
  have hdft : 0 ≤ Real.log 3 * growthExponent d p * γ * (a : ℝ) := by
    have hc : 0 ≤ p := by linarith
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    unfold growthExponent
    positivity
  have hb := (abs_le.mp h.2.2).2
  have hb' := (abs_le.mp h'.2.2).1
  change Real.log (S (n + 2)).toReal ≤ _ at hb
  change -_ ≤ Real.log (S g₀).toReal - _ at hb'
  linarith only [hb, hb', hdft]

end

end AZCondensed.Induction
