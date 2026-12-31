module

public import SpontaneousStochasticity.LocalBlock.CellAssignment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Assignment and buffering at the triadic scales of a local block -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- All the assigned child centers of an interior cell are counted.
The overlap filter with the top cube imposes no further restriction
on these centers, as used in `sections/05-contraction.tex:470`. -/
theorem localBlock_interior_child_meets {d M : ℕ} {a l : Fin d → ℤ}
    {b L : ℝ} (hb : 0 < b)
    (hparent : openCube (fun i => (b * (2 * (M : ℝ) + 1)) * (a i : ℝ))
      (b * (2 * (M : ℝ) + 1)) ⊆ openCube 0 L)
    (hl : l ∈ localBlock_childIndices M a) :
    (openCube (fun i => b * (l i : ℝ)) (3 * b) ∩ openCube 0 L).Nonempty := by
  let y : Vec d := fun i => b * (l i : ℝ)
  have hc : y ∈ openCube y (3 * b) := Set.mem_pi.2 fun i _ =>
    ⟨by linarith only [hb], by linarith only [hb]⟩
  have hp : y ∈ openCube (fun i => (b * (2 * (M : ℝ) + 1)) * (a i : ℝ))
      (b * (2 * (M : ℝ) + 1)) := by
    apply Set.mem_pi.2
    intro i _
    have hi := (localBlock_mem_childIndices.mp hl) i
    have hz : (2 * (M : ℤ) + 1) * a i - (M : ℤ) ≤ l i := by
      have hreal : ((2 * (M : ℝ) + 1) * (a i : ℝ) - (M : ℝ) - 1) < (l i : ℝ) := by
        linarith only [hi.1]
      have hint : (2 * (M : ℤ) + 1) * a i - (M : ℤ) - 1 < l i := by
        exact_mod_cast hreal
      omega
    have hlo : (2 * (M : ℝ) + 1) * (a i : ℝ) - (2 * (M : ℝ) + 1) / 2 < (l i : ℝ) := by
      have hzr : (2 * (M : ℝ) + 1) * (a i : ℝ) - (M : ℝ) ≤ (l i : ℝ) := by exact_mod_cast hz
      linarith only [hzr]
    have h₁ := mul_lt_mul_of_pos_left hlo hb
    have h₂ := mul_lt_mul_of_pos_left hi.2 hb
    change (b * (2 * (M : ℝ) + 1)) * (a i : ℝ) - b * (2 * (M : ℝ) + 1) / 2 <
      b * (l i : ℝ) ∧ b * (l i : ℝ) <
        (b * (2 * (M : ℝ) + 1)) * (a i : ℝ) + b * (2 * (M : ℝ) + 1) / 2
    constructor
    · convert h₁ using 1
      ring
    · convert h₂ using 1
      ring
  exact ⟨y, hc, hparent hp⟩

/-- On the triadic scale, the parent contains exactly the source's
`3 ^ (d * (k₁ + 1))` child indices before imposing the top-cube overlap test. -/
theorem localBlock_card_triadicChildren {d M k1 : ℕ} (a : Fin d → ℤ)
    (hM : 2 * M + 1 = 3 ^ (k1 + 1)) :
    (localBlock_childIndices M a).card = 3 ^ (d * (k1 + 1)) := by
  rw [localBlock_card_childIndices, hM, ← pow_mul, Nat.mul_comm (k1 + 1)]

/-- The extra-layer fraction in the source units. The integer identity gives
the ratio of the two centered triadic sides. -/
theorem localBlock_boundary_count {d N : ℕ} {m h n1 : ℤ} {groups : Finset (Fin d → ℤ)}
    (hgroups : groups ⊆ localBlock_parentGrid d (N + 1))
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (m + h - n1)) :
    ((groups \ localBlock_parentGrid d N).card : ℝ) / (localBlock_parentGrid d N).card ≤
      (2 * d * (3 : ℝ) ^ (d - 1)) * (3 : ℝ) ^ (n1 - m - h) := by
  have ht := localBlock_exteriorFraction_le hgroups
  have hr : (2 * d * (3 : ℝ) ^ (d - 1)) / (2 * (N : ℝ) + 1) =
      (2 * d * (3 : ℝ) ^ (d - 1)) * (3 : ℝ) ^ (n1 - m - h) := by
    rw [hN, div_eq_mul_inv, ← zpow_neg, show -(m + h - n1) = n1 - m - h by omega]
  exact ht.trans_eq hr

/-- The enlarged test window of an interior cell lies in the top parent
cube. This uses the margins chosen in `sections/05-contraction.tex:452,470`. -/
theorem localBlock_cellWindow_subset_topParent {d : ℕ} {m h k k1 k2 : ℤ}
    (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (hk2 : 3 ≤ k2)
    (hh : 4 * (k + k1 + k2) ≤ h) {z : Vec d}
    (hz : z ∈ openCube 0 ((3 : ℝ) ^ (m + h))) :
    openCube z ((3 : ℝ) ^ (m + k + k1 + k2 + 3)) ⊆
      openCube 0 ((3 : ℝ) ^ (m + h + 1)) := by
  have he : m + k + k1 + k2 + 3 ≤ m + h := by omega
  have hp : (3 : ℝ) ^ (m + k + k1 + k2 + 3) ≤ (3 : ℝ) ^ (m + h) :=
    zpow_le_zpow_right₀ (by norm_num) he
  have hL : 0 < (3 : ℝ) ^ (m + h) := by positivity
  intro x hx
  apply Set.mem_pi.2
  intro i hi
  have hzi := Set.mem_pi.1 hz i hi
  have hxi := Set.mem_pi.1 hx i hi
  change 0 - (3 : ℝ) ^ (m + h) / 2 < z i ∧ z i < 0 + (3 : ℝ) ^ (m + h) / 2 at hzi
  change z i - (3 : ℝ) ^ (m + k + k1 + k2 + 3) / 2 < x i ∧
    x i < z i + (3 : ℝ) ^ (m + k + k1 + k2 + 3) / 2 at hxi
  change 0 - (3 : ℝ) ^ (m + h + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + h + 1) / 2
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  exact ⟨by linarith only [hzi.1, hxi.1, hp, hL], by linarith only [hzi.2, hxi.2, hp, hL]⟩

end SpontaneousStochasticity.LocalBlock
