module

public import SpontaneousStochasticity.LocalBlock.GroupCenters
import SpontaneousStochasticity.LocalBlock.GroupWindow
import SpontaneousStochasticity.LocalBlock.ChildWindows
import SpontaneousStochasticity.Dirmean.LocalPairing
import all SpontaneousStochasticity.LocalBlock.GroupMultiplicity
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common lower-shell reference parent and its translates -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

/-- All interior groups are exact translates of the centered lower-shell
reference with the required raw windows. The exterior groups are kept
in the separately counted outer layer. -/
theorem localBlock_referenceGeometry {d : ℕ} (m h k k1 k2 : ℤ)
    (hk : 0 ≤ k) (hk1 : 2 ≤ k1) (hk2 : 3 ≤ k2) (M N : ℕ)
    (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1)) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let L := (3 : ℝ) ^ (m + h)
    let n1 := m + k + k1
    let n2 := n1 + k2
    let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
    let S := localBlock_parentGrid d N
    let Z (a : Fin d → ℤ) := localBlock_groupCenters M b L a
    let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let Z₀ := (localBlock_parentGrid d M).image y
    (∀ a ∈ S, z a ∈ openCube 0 L ∧ Z a = Z₀.image (· + z a)) ∧
    (Z₀.card : ℝ) ≤ ((3 : ℝ) ^ (k1 + 1)) ^ d ∧
    (∀ x ∈ Z₀, ∃ l : Fin d → ℤ, x = (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)) ∧
    (∀ x ∈ Z₀, openCube x ((3 : ℝ) ^ (m + k + 2)) ⊆ openCube 0 ((3 : ℝ) ^ (n2 + 3))) ∧
    (∀ x ∈ localBlock_groupNeighbors m k Z₀,
      openCube x ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (n2 + 3))) := by
  classical
  intro b L n1 n2 z S Z y Z₀
  have hb : 0 < b := by dsimp only [b]; positivity
  have hB : 0 < (3 : ℝ) ^ n1 := by positivity
  have hBr : b * (2 * (M : ℝ) + 1) = (3 : ℝ) ^ n1 := by
    rw [hM]
    dsimp only [b, n1]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hL : L = (2 * (N : ℝ) + 1) * (3 : ℝ) ^ n1 := by
    rw [hN]
    dsimp only [L, n1]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hzero : (0 : Fin d → ℤ) ∈ S := by
    unfold S localBlock_parentGrid
    rw [Finset.mem_Icc]
    exact ⟨fun i => by change -(N : ℤ) ≤ 0; omega, fun i => by change (0 : ℤ) ≤ N; omega⟩
  have hsub (a : Fin d → ℤ) (ha : a ∈ S) : openCube (z a) ((3 : ℝ) ^ n1) ⊆ openCube 0 L := by
    rw [hL]
    exact (localBlock_parentCube_subset_iff hB (a := a)).2 ha
  have hz : z 0 = 0 := by
    funext i
    change (3 : ℝ) ^ n1 * ((0 : ℤ) : ℝ) = 0
    simp
  have hsub₀ : openCube (0 : Vec d) ((3 : ℝ) ^ n1) ⊆ openCube 0 L := by
    simpa only [hz] using hsub 0 hzero
  have hc : localBlock_childIndices M (0 : Fin d → ℤ) = localBlock_parentGrid d M := by
    ext l
    rw [localBlock_childIndices, Finset.mem_map]
    simp only [Pi.zero_apply, mul_zero]
    constructor
    · rintro ⟨i, hi, h⟩
      change i + 0 = l at h
      rw [add_zero] at h
      exact h ▸ hi
    · intro h
      exact ⟨l, h, add_zero _⟩
  have hZ₀ : Z 0 = Z₀ := by
    have hh := localBlock_assignedChildren_eq_of_subset hb (0 : Fin d → ℤ) (by
      rw [hBr]
      exact hsub 0 hzero)
    unfold Z localBlock_groupCenters Z₀
    rw [hh, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨hsub a ha (by rw [Classical.openCube_eq_supBall _ hB]; exact Metric.mem_ball_self (by positivity)), ?_⟩
    rw [← hZ₀]
    have hh := localBlock_groupCenters_interior M (L := L) hb a
    dsimp only at hh
    rw [hBr] at hh
    exact hh (hsub a ha) hsub₀
  · have hh := Finset.card_image_le (s := localBlock_parentGrid d M) (f := y)
    have h : (Z₀.card : ℝ) ≤ (localBlock_parentGrid d M).card := by exact_mod_cast hh
    rwa [localBlock_card_parentGrid, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hM] at h
  · intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨fun i => (3 : ℤ) ^ k.toNat * l i, localBlock_childCenter_fineLattice m k hk l⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    rw [← hc] at hl
    have hh := localBlock_childCore_subset (m + k) k1 hk1 hM hl
    exact hh.trans (by rw [← hz]; exact Dirmean.dirichlet_openCube_mono (z 0) (by omega))
  · have hbounds (x : Vec d) (hx : x ∈ Z₀) :
        ∀ i, 0 - (3 : ℝ) ^ n1 / 2 ≤ x i ∧ x i ≤ 0 + (3 : ℝ) ^ n1 / 2 := by
        have hh := localBlock_groupCenters_bounds M (L := L) hb (0 : Fin d → ℤ)
        rw [hBr] at hh
        have hx' : x ∈ Z 0 := by rwa [hZ₀]
        have h : ∀ i, (z 0) i - (3 : ℝ) ^ n1 / 2 ≤ x i ∧
            x i ≤ (z 0) i + (3 : ℝ) ^ n1 / 2 := hh x hx'
        simpa only [hz, Pi.zero_apply] using h
    intro x hx
    exact (localBlock_groupWindows_subset m k k1 hk hk1 0 Z₀ hbounds x hx).trans
      (Dirmean.dirichlet_openCube_mono 0 (by omega))

end SpontaneousStochasticity.LocalBlock
