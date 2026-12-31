module

public import AnomalousScaling.Prelim.Defs.Error
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.InnerChain
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The absorption of the excess across the separating scales

Step 5d(vi) of Section 11 (`sections/12-order.tex:216–218`): real and vector arithmetic. The gap
between consecutive blocks and the weight `K` of the excess are fixed here.
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

/-- The algebra of `sections/12-order.tex:216–218`: `(1 + T) ξ` up to `C (E + R Φ)` on the inner
cube, then a descent with constant `D` and decay `θ`, absorbed by the weight `K`. -/
private theorem absorb_gap {d : ℕ} {C D B θ E E₁ E₂ R S Φ : ℝ} {ζ ξ₁ ξ₂ : Vec d}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hE : 0 ≤ E) (hR : 0 ≤ R) (hS : 0 ≤ S) (hΦ : 0 ≤ Φ)
    (hB : 0 ≤ B) (hθK : 4 * (2 * D * C) * θ ≤ 1)
    (h₁ : vecNorm (ξ₁ - ζ) + E₁ ≤ C * (E + R * Φ)) (hE₁ : 0 ≤ E₁)
    (h₂ : vecNorm (ξ₂ - ξ₁) ≤ D * (E₁ + B * Φ * S))
    (h₃ : E₂ ≤ D * (θ * E₁ + B * Φ * S)) :
    vecNorm (ξ₂ - ζ) + 4 * (2 * D * C) * E₂ ≤ 4 * (2 * D * C) * E +
      (1 + 4 * (2 * D * C)) * (2 * D * (C + B)) * ((R + S) * Φ) := by
  set K := 4 * (2 * D * C) with hK
  have hC₀ := zero_le_one.trans hC
  have hD₀ := zero_le_one.trans hD
  have hK₀ : 0 ≤ K := by rw [hK]; positivity
  have nR := mul_nonneg hR hΦ
  have nS := mul_nonneg hS hΦ
  set P := E + R * Φ with hP
  have hP₀ : 0 ≤ P := add_nonneg hE nR
  have hv := vecNorm_nonneg (ξ₁ - ζ)
  have t₁ := chain_vecNorm_add_le (ξ₂ - ξ₁) (ξ₁ - ζ)
  rw [sub_add_sub_cancel] at t₁
  have t₂ : D * E₁ ≤ D * (C * P) := mul_le_mul_of_nonneg_left (by linarith only [h₁, hv]) hD₀
  have hCP := mul_nonneg hC₀ hP₀
  have t₃ : C * P ≤ D * (C * P) := le_mul_of_one_le_left hCP hD
  -- the excess on the last cube
  have t₄ : K * E₂ ≤ D * (C * P) + K * (D * (B * (S * Φ))) := by
    have s₁ := mul_le_mul_of_nonneg_left h₃ hK₀
    have s₂ := mul_le_mul_of_nonneg_right hθK (mul_nonneg hD₀ hE₁)
    linarith only [s₁, s₂, t₂]
  have hDC : 0 ≤ D * C := mul_nonneg hD₀ hC₀
  have hDB : 0 ≤ D * B := mul_nonneg hD₀ hB
  have u₁ := mul_nonneg hDC hE
  have u₂ := mul_nonneg hDC nR
  have u₃ := mul_nonneg hDB nR
  have u₄ := mul_nonneg hDC nS
  have u₅ := mul_nonneg hDB nS
  have w₂ := mul_nonneg hK₀ u₂
  have w₃ := mul_nonneg hK₀ u₃
  have w₄ := mul_nonneg hK₀ u₄
  have w₅ := mul_nonneg hK₀ u₅
  have hDC₁ : 1 ≤ D * C := one_le_mul_of_one_le_of_one_le hD hC
  have w₁ := mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith only [hK, hDC₁]) u₂
  have hKE : K * E = 8 * (D * C * E) := by rw [hK]; ring
  have total : vecNorm (ξ₂ - ζ) + K * E₂ ≤
      3 * (D * (C * P)) + D * (B * (S * Φ)) + K * (D * (B * (S * Φ))) := by
    linarith only [t₁, t₂, t₃, t₄, h₁, h₂, hE₁]
  refine total.trans ?_
  rw [hKE, hP]
  clear_value K
  linarith only [u₁, u₂, u₃, u₄, u₅, w₁, w₂, w₃, w₄, w₅]

/-- The two steps of one block, for the slopes `ξ, ξ₁, ξ₂` and the excesses `E, E₁, E₂` on the
large, the inner and the next cube. -/
private theorem finish_gap {d : ℕ} {C D θ E E₁ E₂ R S : ℝ} {ξ ξ₁ ξ₂ : Vec d} {T : Mat d}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hE₀ : 0 ≤ E) (hE₁ : 0 ≤ E₁) (hR₀ : 0 ≤ R) (hR₁ : R ≤ 5) (hS : 0 ≤ S)
    (hθK : 4 * (2 * D * C) * θ ≤ 1)
    (hT : 1 ≤ matrixOperatorNorm (1 + T)) (hT₁ : matrixOperatorNorm T ≤ 1)
    (h₁ : vecNorm (ξ₁ - matVecMul (1 + T) ξ) + E₁ ≤ C * (E + R * (vecNorm ξ + E)))
    (hd : ∀ α : ℝ, vecNorm ξ₁ + E₁ ≤ α → vecNorm (ξ₂ - ξ₁) ≤ D * (E₁ + α * S) ∧
      E₂ ≤ D * (θ * E₁ + α * S)) :
    vecNorm ξ₂ + 4 * (2 * D * C) * E₂ ≤ matrixOperatorNorm (1 + T) *
      Real.exp ((1 + 4 * (2 * D * C)) * (2 * D * (C + (2 + 7 * C))) * (R + S)) *
        (vecNorm ξ + 4 * (2 * D * C) * E) := by
  have hC₀ := zero_le_one.trans hC
  have hD₀ := zero_le_one.trans hD
  let K := 4 * (2 * D * C)
  have hDC : 1 ≤ D * C := one_le_mul_of_one_le_of_one_le hD hC
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hDC]
  have hK₀ := zero_le_one.trans hK
  let B := 2 + 7 * C
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C₇ := (1 + K) * (2 * D * (C + B))
  have hC₇ : 0 ≤ C₇ := by dsimp only [C₇]; positivity
  have hξ₀ := vecNorm_nonneg ξ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = vecNorm ξ + E := ⟨_, rfl⟩
  have hΦ₀ : 0 ≤ Φ := by rw [hΦ]; positivity
  rw [← hΦ] at h₁
  -- the level on the inner cube
  have hα : vecNorm ξ₁ + E₁ ≤ B * Φ := by
    have t₁ := chain_vecNorm_add_le (ξ₁ - matVecMul (1 + T) ξ)
      (matVecMul (1 + T) ξ)
    rw [sub_add_cancel] at t₁
    have t₂ : vecNorm (matVecMul (1 + T) ξ) ≤ 2 * Φ := by
      have s₁ : matVecMul (1 + T) ξ = ξ + matVecMul T ξ := by
        rw [add_matVecMul]
        exact congrArg (· + _) (Matrix.one_mulVec ξ)
      have s₂ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm T ξ
      have s₃ := mul_le_mul_of_nonneg_right hT₁ hξ₀
      rw [s₁]
      linarith only [chain_vecNorm_add_le ξ (matVecMul T ξ), s₂, s₃, hΦ, hE₀]
    have t₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₁ hΦ₀) hC₀
    have t₄ : C * E ≤ C * Φ := mul_le_mul_of_nonneg_left (by linarith only [hΦ, hξ₀]) hC₀
    have t₅ := mul_nonneg hC₀ hΦ₀
    dsimp only [B]
    linarith only [t₁, t₂, t₃, t₄, t₅, h₁]
  obtain ⟨h₂, h₃⟩ := hd _ hα
  have h₄ := absorb_gap hC hD hE₀ hR₀ hS hΦ₀ hB hθK h₁ hE₁ h₂ h₃
  have hΦK : Φ ≤ vecNorm ξ + K * E := by
    have t₁ := mul_le_mul_of_nonneg_right hK hE₀
    linarith only [hΦ, t₁]
  refine block_readout T hT hK₀ (R := C₇ * (R + S)) (mul_nonneg hC₇ (add_nonneg hR₀ hS)) hE₀ ξ ξ₂
    (E' := E₂) (h₄.trans (add_le_add_right ?_ _))
  have t₁ := mul_le_mul_of_nonneg_left hΦK (mul_nonneg hC₇ (add_nonneg hR₀ hS))
  exact (mul_assoc _ _ _).symm.le.trans t₁

/-- Large gaps absorb a fixed factor. -/
private theorem exists_gap (K : ℝ) (k : ℕ) :
    ∃ g : ℕ, k + 1 ≤ g ∧ K * (3 : ℝ) ^ (-((g : ℝ) / 4)) ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (show (1 : ℝ) < 3 by norm_num)
  refine ⟨4 * n + k + 1, by omega, ?_⟩
  have h₁ : (3 : ℝ) ^ (-(((4 * n + k + 1 : ℕ) : ℝ) / 4)) ≤ ((3 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := Nat.cast_nonneg (α := ℝ) k
    push_cast
    linarith only [this]
  have h₂ : (0 : ℝ) < 3 ^ n := by positivity
  calc K * (3 : ℝ) ^ (-(((4 * n + k + 1 : ℕ) : ℝ) / 4))
      ≤ 3 ^ n * (3 : ℝ) ^ (-(((4 * n + k + 1 : ℕ) : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hn.le (by positivity)
    _ ≤ 3 ^ n * ((3 : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_left h₁ h₂.le
    _ = 1 := mul_inv_cancel₀ h₂.ne'

/-- The gap `g`, the weight `K` and the constant `C₇`, from the constants of the inner estimate
and of the descent across the separating scales. -/
theorem exists_gap_constants {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (k : ℕ) :
    ∃ (g : ℕ) (K C₇ : ℝ), k + 1 ≤ g ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧
      ∀ (d : ℕ) (E E₁ E₂ R S : ℝ) (ξ ξ₁ ξ₂ : Vec d) (T : Mat d), 0 ≤ E → 0 ≤ E₁ → 0 ≤ R → R ≤ 5 →
      0 ≤ S → 1 ≤ matrixOperatorNorm (1 + T) → matrixOperatorNorm T ≤ 1 →
      vecNorm (ξ₁ - matVecMul (1 + T) ξ) + E₁ ≤ C * (E + R * (vecNorm ξ + E)) →
      (∀ α : ℝ, vecNorm ξ₁ + E₁ ≤ α → vecNorm (ξ₂ - ξ₁) ≤ D * (E₁ + α * S) ∧
        E₂ ≤ D * ((3 : ℝ) ^ (-((g : ℝ) / 4)) * E₁ + α * S)) →
      vecNorm ξ₂ + K * E₂ ≤ matrixOperatorNorm (1 + T) * Real.exp (C₇ * (R + S)) *
        (vecNorm ξ + K * E) := by
  obtain ⟨g, hgk, hgK⟩ := exists_gap (4 * (2 * D * C)) k
  have hDC : 1 ≤ D * C := one_le_mul_of_one_le_of_one_le hD hC
  refine ⟨g, 4 * (2 * D * C), (1 + 4 * (2 * D * C)) * (2 * D * (C + (2 + 7 * C))), hgk,
    by linarith only [hDC], ?_, ?_⟩
  · refine one_le_mul_of_one_le_of_one_le (by linarith only [hDC]) ?_
    linarith only [hDC, hD]
  · intro d E E₁ E₂ R S ξ ξ₁ ξ₂ T hE hE₁ hR hR₁ hS hT hT₁ h₁ hd
    exact finish_gap hC hD hE hE₁ hR hR₁ hS hgK hT hT₁ h₁ hd

end QuenchedIntermittency.OrderBlock
