module

public import SpontaneousStochasticity.Newton.Divergence
public import SpontaneousStochasticity.Newton.Holder

/-! # The Newtonian divergence lift and its size and Hölder bounds -/

public section

open Homogenization MeasureTheory WithLp Function Set
open scoped ENNReal

namespace SpontaneousStochasticity.Newton

/-- The Newtonian field of a bounded load on a translated triadic cube has the given
weak divergence, belongs to L∞ on the cube, and satisfies both bounds with one dimension-only constant. -/
theorem newtonian_field (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      let a := (3 : ℝ) ^ M
      let Q := openCube z a
      let F := newtonField z a b
      let μ := volume.restrict Q
      MemLp b ∞ μ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x)) ∧
      MemLp F ∞ μ ∧
      lpNorm F ∞ μ ≤ C * a * lpNorm b ∞ μ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ closure Q, ∀ x' ∈ closure Q,
        (3 : ℝ) ^ (s * (M : ℝ)) * ‖F x - F x'‖ ≤
          (C / (1 - s)) * a * lpNorm b ∞ μ *
            ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s := by
  obtain ⟨C₀, hC₀, h₀⟩ := newton_field_divergence_and_size d hd
  obtain ⟨C₁, _, h₁⟩ := newton_field_scaled_holder d hd
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro z M b a Q F μ hb
  have ha : 0 ≤ a := zpow_nonneg (by norm_num) _
  have hB : 0 ≤ lpNorm b ∞ μ := lpNorm_nonneg
  obtain ⟨hdiv, hF, hsize⟩ := h₀ z M b hb
  refine ⟨hdiv, hF, hsize.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) ha) hB
  · intro s hs hs' x hx x' hx'
    refine (h₁ z M b hb s hs hs' x hx x' hx').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right C₀ C₁)
          (sub_nonneg.mpr hs'.le)) ha) hB) (Real.rpow_nonneg (norm_nonneg _) _)

end SpontaneousStochasticity.Newton
