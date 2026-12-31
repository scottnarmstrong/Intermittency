module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Cone
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldProfile
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular

/-! # The error of a block on the cone, and the slope on a smaller cube

Section 11, Step 6f (`12-order.tex:348–362`): under the induction hypothesis the error of (e.ord6.step) is at
most `R a_j`; and the passage from `W_0^+` to `U_*` in (e.ord6.top).
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderLowerBlock

/-- On the cone `|ξ - a e₁| ≤ a/4` with `E ≤ a`, the error `t (|ξ| + E)` is at most `(9/4) t a`. -/
theorem cone_error_le {d : ℕ} [NeZero d] {ξ : Vec d} {E t : ℝ} (ht : 0 ≤ t)
    (ha : 0 < ξ 0) (hcone : vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4) (hE : E ≤ ξ 0) :
    t * (vecNorm ξ + E) ≤ 9 / 4 * t * ξ 0 := by
  have he : vecNorm (basisVec (0 : Fin d)) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
  have h1 := chain_vecNorm_add_le (ξ - ξ 0 • basisVec 0) (ξ 0 • basisVec 0)
  rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos ha, he, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith only [h1, hcone, hE] : vecNorm ξ + E ≤ 9 / 4 * ξ 0) ht
  linarith only [h2]

/-- **(e.ord6.top), the comparison.** If `9/10 e^g ≤ a₀ = ξ₀·e₁`, `E₀ ≤ t a₀`, and the slope `ζ` and the
excess `E` on a smaller cube satisfy `|ζ - ξ₀| ≤ P E₀`, `E ≤ P E₀` with `P t ≤ min(1/3, δ₀/2)`, then
`|ζ| ≥ e^g/2` and `E ≤ δ₀ |ζ|`. -/
theorem slope_of_smaller_cube {d : ℕ} [NeZero d] {ξ ζ : Vec d} {E₀ E P t g δ₀ : ℝ} (hP : 0 ≤ P)
    (hδ₀ : 0 < δ₀) (ha : 0 < ξ 0) (hgain : 9 / 10 * Real.exp g ≤ ξ 0) (hE₀ : E₀ ≤ t * ξ 0)
    (hζ : vecNorm (ζ - ξ) ≤ P * E₀) (hE : E ≤ P * E₀) (hs₁ : P * t ≤ 1 / 3) (hs₂ : P * t ≤ δ₀ / 2) :
    1 / 2 * Real.exp g ≤ vecNorm ζ ∧ E ≤ δ₀ * vecNorm ζ := by
  have h0 : P * E₀ ≤ P * t * ξ 0 := by
    have := mul_le_mul_of_nonneg_left hE₀ hP
    linarith only [this]
  have h1 : ξ 0 ≤ vecNorm ξ := (le_abs_self _).trans (ShellQuadrupole.abs_apply_le_vecNorm ξ 0)
  have h2 := chain_vecNorm_add_le (ξ - ζ) ζ
  rw [sub_add_cancel, ShellGrowth.vecNorm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_right hs₁ ha.le
  have h4 := mul_le_mul_of_nonneg_right hs₂ ha.le
  have h5 : 2 / 3 * ξ 0 ≤ vecNorm ζ := by linarith only [h0, h1, h2, h3, hζ]
  have h6 := mul_le_mul_of_nonneg_left h5 hδ₀.le
  have h7 : 0 ≤ δ₀ * ξ 0 := by positivity
  exact ⟨by linarith only [h5, hgain, Real.exp_pos g], by linarith only [h0, h4, h6, hE, h7]⟩

end QuenchedIntermittency.OrderLowerBlock
