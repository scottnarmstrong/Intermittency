module

public import SpontaneousStochasticity.LocalBlock.GroupNeighbors
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Locality of the fine score average inside each parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

/-- All fine pairing windows of a group lie in its one-scale larger
parent. This uses the half-open assignment bounds and applies to
exterior groups as well. -/
theorem localBlock_groupWindows_subset {d : ℕ} (m k k1 : ℤ)
    (hk : 0 ≤ k) (hk1 : 2 ≤ k1) (z : Vec d) (Z : Finset (Vec d))
    (hZ : ∀ y ∈ Z, ∀ i,
      z i - (3 : ℝ) ^ (m + k + k1) / 2 ≤ y i ∧
        y i ≤ z i + (3 : ℝ) ^ (m + k + k1) / 2) :
    ∀ x ∈ localBlock_groupNeighbors m k Z,
      openCube x ((3 : ℝ) ^ (m + 1)) ⊆ openCube z ((3 : ℝ) ^ (m + k + k1 + 1)) := by
  intro x hx p hp
  rw [localBlock_groupNeighbors, Finset.mem_biUnion] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq₁, hq₂⟩ := (localBlock_mem_fineNeighbors m k y l).mp hl
  let x : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let a := (3 : ℝ) ^ m
  let r := (3 : ℝ) ^ (m + k)
  let B := (3 : ℝ) ^ (m + k + k1)
  have ha : a ≤ r := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : r * 9 ≤ B := by
    change (3 : ℝ) ^ (m + k) * 9 ≤ (3 : ℝ) ^ (m + k + k1)
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) (m + k) k1]
    exact mul_le_mul_of_nonneg_left ((show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num).le.trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk1)) (by positivity)
  apply Set.mem_pi.2
  intro i hi
  have hpi := Set.mem_pi.1 hp i hi
  have hqi₁ := Set.mem_pi.1 hq₁ i hi
  have hqi₂ := Set.mem_pi.1 hq₂ i hi
  change x i - (3 : ℝ) ^ (m + 1) / 2 < p i ∧ p i < x i + (3 : ℝ) ^ (m + 1) / 2 at hpi
  change x i - a / 2 < q i ∧ q i < x i + a / 2 at hqi₁
  change y i - r / 2 < q i ∧ q i < y i + r / 2 at hqi₂
  change z i - (3 : ℝ) ^ (m + k + k1 + 1) / 2 < p i ∧ p i < z i + (3 : ℝ) ^ (m + k + k1 + 1) / 2
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpi
  have hZ' : z i - B / 2 ≤ y i ∧ y i ≤ z i + B / 2 := hZ y hy i
  exact ⟨by linarith only [hpi.1, hqi₁.2, hqi₂.1, hZ'.1, ha, hr, hB],
    by linarith only [hpi.2, hqi₁.1, hqi₂.2, hZ'.2, ha, hr, hB]⟩

end SpontaneousStochasticity.LocalBlock
