module

public import SpontaneousStochasticity.Perturb.Grid
public import Algsuperdiff.Section4.Support.NormalizedL2
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.OscillationHolder
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Chaining the local Hölder seminorms across the expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

/-- All near pairs in the expansion cube lie in a common cube of scale
(m+1) from a cover of cardinality (3^{d(n_2-m+3)}).
The chaining bound is normalized at the scale of the expansion cube. -/
theorem omission_holder_from_cover {d : ℕ} (m n : ℤ) (hmn : m + 1 ≤ n)
    (u : Vec d → ℝ) {β A : ℝ} (hβ₁ : β ≤ 1) (hA : 0 ≤ A) :
    let k := (n - m - 1).toNat
    let V := Perturb.perturbGrid d (n + 1) k
    (∀ v ∈ V,
      HolderSeminormBoundOn (openCube (triadicLatticePoint m v) ((3 : ℝ) ^ (m + 1)))
        (1 - β) ((3 : ℝ) ^ (β * (m : ℝ)) * A) u) →
    V.card = 3 ^ (d * (n - m + 3).toNat) ∧
    HolderSeminormBoundOn (openCube 0 (2 * (3 : ℝ) ^ (n + 2))) (1 - β)
      (4 * (3 : ℝ) ^ (β * ((n + 2 : ℤ) : ℝ)) * A) u := by
  intro k V hlocal
  have hk : (k : ℤ) = n - m - 1 := Int.toNat_of_nonneg (by omega)
  have he₁ : n + 1 - (k : ℤ) - 2 = m := by omega
  have he₂ : n + 1 - (k : ℤ) - 1 = m + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [Perturb.perturbGrid_card]
    congr 2
    omega
  let j := n + 2
  let Q := openCube (0 : Vec d) (2 * (3 : ℝ) ^ j)
  let N := 4 * 3 ^ (j - m).toNat
  let a := (3 : ℝ) ^ m / 2
  have hjm : 0 ≤ j - m := by dsimp only [j]; omega
  have hN : 0 < N := by dsimp only [N]; positivity
  have hQ : Convex ℝ Q := by
    change Convex ℝ (openCube 0 (2 * (3 : ℝ) ^ j))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact convex_ball _ _
  have hNa : (N : ℝ) * a = 2 * (3 : ℝ) ^ j := by
    dsimp only [N, a]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
      Int.toNat_of_nonneg hjm]
    calc
      _ = 2 * ((3 : ℝ) ^ (j - m) * 3 ^ m) := by ring
      _ = _ := by rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  have hdiam : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ (N : ℝ) * a := by
    intro x hx y hy
    rw [hNa, ← dist_eq_norm]
    have hr : 0 < 2 * (3 : ℝ) ^ j := by positivity
    change x ∈ openCube 0 (2 * (3 : ℝ) ^ j) at hx
    change y ∈ openCube 0 (2 * (3 : ℝ) ^ j) at hy
    rw [Classical.openCube_eq_supBall _ hr, Metric.mem_ball] at hx hy
    linarith only [dist_triangle x 0 y, dist_comm (0 : Vec d) y, hx, hy]
  have hside : (2 / 3 : ℝ) * (3 : ℝ) ^ (n + 1 + 2) = 2 * (3 : ℝ) ^ j := by
    rw [show n + 1 + 2 = j + 1 by dsimp only [j]; omega, zpow_add_one₀ (by norm_num)]
    ring
  have hsmall : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ a →
      |u x - u y| ≤ (3 : ℝ) ^ (β * (m : ℝ)) * A * ‖x - y‖ ^ (1 - β) := by
    intro x hx y hy hxy
    have hmem : x ∈ openCube 0 ((2 / 3 : ℝ) * (3 : ℝ) ^ (n + 1 + 2)) := by rwa [hside]
    have hdist : dist x y < (3 : ℝ) ^ (n + 1 - (k : ℤ) - 2) := by
      rw [he₁, dist_eq_norm]
      exact hxy.trans_lt (half_lt_self (by positivity))
    obtain ⟨v, hv, _, hx', hy'⟩ :=
      Perturb.perturb_grid_near_pair (n + 1) k (by norm_num) (by norm_num) hmem hdist
    rw [he₁, he₂] at hx' hy'
    simpa only [Real.norm_eq_abs] using hlocal v hv x hx' y hy'
  have H := holderSeminormBoundOn_of_local_of_convex hQ hN hdiam hsmall
  have hNβ : (N : ℝ) ^ (1 - (1 - β)) * ((3 : ℝ) ^ (β * (m : ℝ)) * A) ≤
      4 * (3 : ℝ) ^ (β * (j : ℝ)) * A := by
    rw [show 1 - (1 - β) = β by ring]
    have hN' : (N : ℝ) = 4 * (3 : ℝ) ^ (j - m) := by
      dsimp only [N]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg hjm]
    rw [hN', Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ))]
    rw [← mul_assoc, mul_assoc ((4 : ℝ) ^ β), ← Real.rpow_add (by norm_num : 0 < (3 : ℝ))]
    rw [show ((↑(j - m) : ℝ) * β + β * (m : ℝ)) = β * (j : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ₁).trans_eq (Real.rpow_one 4))
        (by positivity)) hA
  intro x hx y hy
  exact (H x hx y hy).trans (mul_le_mul_of_nonneg_right hNβ (Real.rpow_nonneg (norm_nonneg _) _))

end SpontaneousStochasticity.Omit
