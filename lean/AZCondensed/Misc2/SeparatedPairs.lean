module

public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Prelim.Grid.Cover
import Mathlib.Data.Nat.Find

/-! # The unique distance scale of a separated pair of lattice points -/

public section

open Homogenization Algsuperdiff.Section4.Support

namespace AZCondensed.Maximal

/-- Equation (6.25). The separated distance between two grid points of the parent cube belongs to
exactly one of the half-open distance bands indexed by the earlier ladder scales. -/
theorem existsUnique_separated_pair_scale {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (_hg₁ : g₀ ≤ n + blockLength γ + 1)
    (b : ℕ) (u v : Fin d → ℤ) :
    let h := blockLength γ
    let g (i : ℕ) := g₀ + (i : ℤ) * h
    let x := triadicLatticePoint n u
    let x' := triadicLatticePoint n v
    u ∈ cellIndex d n (g b - 2) → v ∈ cellIndex d n (g b - 2) →
    (2 + Real.sqrt d) * (3 : ℝ) ^ g₀ < ‖x - x'‖ →
    ∃! a : ℕ, a < b ∧ (2 + Real.sqrt d) * (3 : ℝ) ^ g a < ‖x - x'‖ ∧
      ‖x - x'‖ ≤ (2 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1) := by
  classical
  intro h g x x' hu hv hsep
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have hbg : n ≤ g b - 2 := by
    have hb : 0 ≤ (b : ℤ) * h := mul_nonneg (by positivity) hh.le
    dsimp only [g]
    omega
  let D := ‖x - x'‖
  let F (i : ℕ) : ℝ := (2 + Real.sqrt d) * (3 : ℝ) ^ g i
  have hF : StrictMono F := by
    intro i j hij
    have hgij : g i < g j := by
      dsimp only [g]
      have hijZ : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
      exact add_lt_add_right (mul_lt_mul_of_pos_right hijZ hh) _
    exact mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ (by norm_num) hgij) (by positivity)
  have hupper : D ≤ F b := by
    have hx := AZCondensed.Prelim.latticePoint_margin hbg hu
    have hx' := AZCondensed.Prelim.latticePoint_margin hbg hv
    change 2 * ‖x‖ ≤ (3 : ℝ) ^ (g b - 2) - 3 ^ n at hx
    change 2 * ‖x'‖ ≤ (3 : ℝ) ^ (g b - 2) - 3 ^ n at hx'
    calc
      D ≤ ‖x‖ + ‖x'‖ := norm_sub_le _ _
      _ ≤ (3 : ℝ) ^ (g b - 2) := by linarith only [hx, hx', zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
      _ ≤ (3 : ℝ) ^ g b := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ F b := le_mul_of_one_le_left (by positivity) (by linarith only [Real.sqrt_nonneg (d : ℝ)])
  have hlower : F 0 < D := by
    simpa only [F, g, Nat.cast_zero, zero_mul, add_zero, D] using hsep
  have hex : ∃ j : ℕ, D ≤ F j := ⟨b, hupper⟩
  let m := Nat.find hex
  have hm : D ≤ F m := Nat.find_spec hex
  have hmb : m ≤ b := Nat.find_min' hex hupper
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0] at hm
    exact (not_le_of_gt hlower) hm
  let a := m - 1
  have ham : a + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)
  have hal : F a < D := lt_of_not_ge (Nat.find_min hex (show a < m by omega))
  have hah : D ≤ F (a + 1) := ham ▸ hm
  refine ⟨a, ⟨by omega, hal, hah⟩, ?_⟩
  intro j hj
  change j < b ∧ F j < D ∧ D ≤ F (j + 1) at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (not_le_of_gt hal) (hj.2.2.trans (hF.monotone (by omega)))
  · exact (not_le_of_gt hj.2.1) (hah.trans (hF.monotone (by omega)))

end AZCondensed.Maximal
