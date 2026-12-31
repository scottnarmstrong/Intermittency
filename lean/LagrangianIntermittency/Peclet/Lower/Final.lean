module

public import LagrangianIntermittency.Peclet.Lower.Dual
public import LagrangianIntermittency.Peclet.Lower.Lower

/-! # The lower bound `G_p(m) ≥ c Pe_m^{A_d(p)(1 - C/h)}` of Theorem 3.13 (`sections/05:69-74`)

`lipec_lower_of_moment` combines `lipec_lower_structureFn` (the cell structure function bound) with
`lipec_structureFn_le` (`𝒮_p ≤ κ⁻¹ G_p`); the sphere moment is its input `hmom`. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- **Lower bound for `G_p`**, given the sphere moment `∫ |w·ξ|^p dσ = κ_p |w|^p` for `p ≥ 2`. -/
theorem lipec_lower_of_moment (d : ℕ) (hd : 2 ≤ d)
    (hmom : ∀ p : ℝ, 2 ≤ p → ∃ κ : ℝ, 0 < κ ∧ ∀ w : Vec d,
      ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p ∂sphereProb d =
        κ * Book.Ch02.vecNorm w ^ p)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C₁ γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₁ ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp : ℝ, 0 < cγp ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m →
      ENNReal.ofReal (cγp * pecletNumber M m ^ (growthExponent d p * (1 - C₁ / blockLength κ γ))) ≤
        pointwiseGradMoment M p m := by
  obtain ⟨c, C₁, γ₁, hc0, hc1, hC₁, hγ₁, hγ₁1, H⟩ := lipec_lower_structureFn d hd cstar hcstar κ hκ
  refine ⟨c, C₁, γ₁, hc0, hc1, hC₁, hγ₁, hγ₁1, fun γ hγ hγle p hp hpc ↦ ?_⟩
  obtain ⟨cγp, hcγp, H'⟩ := H γ hγ hγle p hp hpc
  obtain ⟨κp, hκp, hm⟩ := hmom p hp
  refine ⟨cγp * κp, mul_pos hcγp hκp, fun M hM hrot m hPe ↦ ?_⟩
  obtain ⟨n, hl, H''⟩ := H' M hM hrot m hPe
  obtain ⟨e', he'⟩ : ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by
      change ‖(WithLp.toLp 2 (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1
      simp⟩
  have h1 := H'' e' he'
  have h2 := lipec_structureFn_le M (by linarith) hκp hm he' hl
  have h3 := h1.trans h2
  calc ENNReal.ofReal (cγp * κp * pecletNumber M m ^ (growthExponent d p * (1 - C₁ / blockLength κ γ)))
      = ENNReal.ofReal κp * ENNReal.ofReal (cγp * pecletNumber M m ^
          (growthExponent d p * (1 - C₁ / blockLength κ γ))) := by
        rw [← ENNReal.ofReal_mul hκp.le]; congr 1; ring
    _ ≤ ENNReal.ofReal κp * (ENNReal.ofReal κp⁻¹ * pointwiseGradMoment M p m) := by gcongr
    _ = pointwiseGradMoment M p m := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκp.le, mul_inv_cancel₀ hκp.ne', ENNReal.ofReal_one, one_mul]

end LagrangianIntermittency.Peclet
