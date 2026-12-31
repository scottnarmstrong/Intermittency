module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Triadic scale arithmetic in the perturbation bound -/

public section

namespace SpontaneousStochasticity.Perturb

private theorem perturb_tri_pow (x y : ℝ) :
    (3 : ℝ) ^ x * (3 : ℝ) ^ y = (3 : ℝ) ^ (x + y) :=
  (Real.rpow_add (by norm_num) _ _).symm

/-- Conversion from the half-Hölder small-cube load to the two terms
normalized at the parent scale. -/
theorem perturb_load_rescale (m k β sM sJ C G H P : ℝ) (hs : 0 < sM) :
    let j := m - k
    let α := 1 - β
    sJ⁻¹ * (3 : ℝ) ^ (3 * j / 2) *
        (C * (3 : ℝ) ^ ((α - 1 / 2) * j) * (G + sM * (3 : ℝ) ^ (-m) * H * P)) =
      C * (sM / sJ) * (3 : ℝ) ^ j * (3 : ℝ) ^ (-α * k) *
        (sM⁻¹ * (3 : ℝ) ^ (α * m) * G + H * ((3 : ℝ) ^ (-β * m) * P)) := by
  intro j α
  have he : (3 : ℝ) ^ (3 * j / 2) * (3 : ℝ) ^ ((α - 1 / 2) * j) =
      (3 : ℝ) ^ j * (3 : ℝ) ^ (α * j) := by
    rw [perturb_tri_pow, perturb_tri_pow]
    congr 1
    ring
  have hG : (3 : ℝ) ^ (-α * k) * (3 : ℝ) ^ (α * m) = (3 : ℝ) ^ (α * j) := by
    rw [perturb_tri_pow]
    congr 1
    dsimp [j]
    ring
  have hP : (3 : ℝ) ^ (-α * k) * (3 : ℝ) ^ (-β * m) =
      (3 : ℝ) ^ (α * j) * (3 : ℝ) ^ (-m) := by
    rw [perturb_tri_pow, perturb_tri_pow]
    congr 1
    dsimp [j, α]
    ring
  calc
    _ = C * sJ⁻¹ * ((3 : ℝ) ^ (3 * j / 2) * (3 : ℝ) ^ ((α - 1 / 2) * j)) *
        (G + sM * (3 : ℝ) ^ (-m) * H * P) := by ring
    _ = C * (sM / sJ) * (3 : ℝ) ^ j *
        (sM⁻¹ * ((3 : ℝ) ^ (-α * k) * (3 : ℝ) ^ (α * m)) * G +
          H * (((3 : ℝ) ^ (-α * k) * (3 : ℝ) ^ (-β * m)) * P)) := by
      rw [he, hG, hP, div_eq_mul_inv]
      field_simp
    _ = _ := by ring

/-- The factor from the local depth bound after extracting (3^{eta Y})
and changing the scaled seminorm to scale (m). -/
theorem perturb_depth_rescale (m k β Y M : ℝ) :
    let j := m - k
    (3 : ℝ) ^ (-β * m) / (3 : ℝ) ^ ((1 - β) * j) * (3 : ℝ) ^ (β * (Y + M * k)) =
      (3 : ℝ) ^ (β * Y) * (3 : ℝ) ^ ((β * M - β) * k) * (3 : ℝ) ^ (-j) := by
  intro j
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
  simp only [perturb_tri_pow]
  congr 1
  dsimp [j]
  ring

/-- Restricting the (L^2) term from scale (m+2) to (m-k) costs the
volume factor and one inverse length. -/
theorem perturb_oscillation_rescale (d m k : ℝ) :
    let j := m - k
    (3 : ℝ) ^ (-j) * (3 : ℝ) ^ (d / 2 * (m + 2 - j)) =
      (3 : ℝ) ^ d * (3 : ℝ) ^ ((1 + d / 2) * k) * (3 : ℝ) ^ (-m) := by
  intro j
  simp only [perturb_tri_pow]
  congr 1
  dsimp [j]
  ring

/-- The allowance contributes at most (3^{k/4}) to the oscillation term. -/
theorem perturb_depth_oscillation_factor {β M k : ℝ} (hβ : 0 ≤ β) (hk : 0 ≤ k)
    (hM : β * M ≤ 1 / 4) :
    (3 : ℝ) ^ ((β * M - β) * k) ≤ (3 : ℝ) ^ (k / 4) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : β * M - β ≤ 1 / 4 := by linarith only [hM, hβ]
  exact (mul_le_mul_of_nonneg_right h hk).trans_eq (by ring)

/-- The normalized perturbation load decays at least as (3^{-k/2}).
The disorder and the linear depth allowance each spend at most (k/4). -/
theorem perturb_depth_load_factor {β M k gamma : ℝ} (hk : 0 ≤ k)
    (hM : β * M ≤ 1 / 4) (hγ : gamma ≤ 1 / 4) :
    (3 : ℝ) ^ ((β * M - β) * k) * (3 : ℝ) ^ (gamma * k) * (3 : ℝ) ^ (-(1 - β) * k) ≤
      (3 : ℝ) ^ (-k / 2) := by
  simp only [perturb_tri_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ = (β * M + gamma - 1) * k := by ring
    _ ≤ (-1 / 2 : ℝ) * k := mul_le_mul_of_nonneg_right (by linarith only [hM, hγ]) hk
    _ = _ := by ring

end SpontaneousStochasticity.Perturb
