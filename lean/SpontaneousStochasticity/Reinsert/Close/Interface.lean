module

public import SpontaneousStochasticity.Interfaces.Reinsert

/-! # The common block estimate from the two reinsertion comparisons -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Reinsert Grad
open scoped ENNReal

/-- Combine `e.reinsertion.diffusivity` and `e.reinsertion.pairing` with the quantifier order of
sections/05-contraction.tex:284–293. -/
theorem reinsertionStmt_cond (hDiff : reinsertionDiffusivityStmt)
    (hPair : reinsertionPairingStmt) : reinsertionStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨C₁, hC₁, H₁⟩ := hDiff d cstar hcstar hd Creg K1 cH hreg henergy
  obtain ⟨C₂, hC₂, H₂⟩ := hPair d cstar hcstar hd Creg K1 cH hreg henergy
  let C := max C₁ C₂
  have hCreg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro c1 hc1 hcK
  obtain ⟨g₁, hg₁, h32, hreg₁, h8, H₁⟩ := H₁ c1 hc1 hcK
  obtain ⟨g₂, hg₂, _, _, _, H₂⟩ := H₂ c1 hc1 hcK
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_, ?_, ?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _))
      (zero_le_one.trans hCreg)) (min_le_left _ _)).trans hreg₁
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans h8
  intro γ hg hgmin P hP ν m h₀ hm h h₄ hh₀ hh₀'
  obtain ⟨ρ₁, hk₁, hD⟩ := H₁ γ hg (hgmin.trans (min_le_left _ _)) P hP ν m h₀ hm h₄ hh₀ hh₀'
  obtain ⟨ρ₂, hk₂, hP'⟩ := H₂ γ hg (hgmin.trans (min_le_right _ _)) P hP ν m h₀ hm h₄ hh₀ hh₀'
  have hLaw : shellSkewCoeffLaw P ν hk₁ = shellSkewCoeffLaw P ν hk₂ := rfl
  change |(effectiveDiffusivity P hP (m + h) ν : ℝ) -
        shellEffectiveConductivity (shellSkewCoeffLaw P ν hk₁)| ≤ _ at hD
  rw [hLaw] at hD
  have hmono (k : ℝ) (hk : k ≤ C) :
      k * γ * (h₀ : ℝ) * (effectiveDiffusivity P hP m ν : ℝ) ≤
        C * γ * (h₀ : ℝ) * (effectiveDiffusivity P hP m ν : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hg.le) (by exact_mod_cast zero_le_one.trans hh₀))
      (effectiveDiffusivity P hP m ν).2.le
  refine ⟨ρ₂, hk₂, hD.trans (hmono C₁ (le_max_left _ _)), ?_⟩
  unfold reinsertionBounds at hP' ⊢
  exact hP'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono C₂ (le_max_right _ _))) _)

end SpontaneousStochasticity.Reinsert
