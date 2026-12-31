module

public import SpontaneousStochasticity.LocalBlock.CellColors
public import SpontaneousStochasticity.Interfaces.Dirmean

/-! # The prescribed colors separate both scales of lower-shell tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean

/-- The lower bound on the child scale dominates the dimension-dependent
range of dependence. -/
theorem localBlock_childScale_range {d : ℕ} (hd : 2 ≤ d) {k : ℤ}
    (hk : dirichletCellMinScale d ≤ k) :
    2 ≤ k ∧ Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ k := by
  let R := Real.log (Real.sqrt (d : ℝ)) / Real.log 3
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : 1 ≤ Real.sqrt (d : ℝ) :=
    (Real.sqrt_le_sqrt (by linarith only [hdR] : (1 : ℝ) ≤ d)).trans_eq' Real.sqrt_one
  have hR : 0 ≤ R := div_nonneg (Real.log_nonneg hroot) (Real.log_pos (by norm_num)).le
  have hceil : (0 : ℤ) ≤ ⌈R⌉ := Int.le_ceil_iff.mpr (by push_cast; linarith only [hR])
  change ⌈R⌉ + 2 ≤ k at hk
  refine ⟨by omega, ?_⟩
  have hreal : R ≤ (k : ℝ) := (Int.le_ceil R).trans
    (Int.cast_le.mpr (by omega))
  rw [← Real.rpow_intCast]
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)
    (lt_of_lt_of_le zero_lt_one hroot)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hreal

/-- With the child lattice spacing and the residue period 3^4, the
child test windows have at least the required cutoff separation. -/
theorem localBlock_childColors_separated {d : ℕ} (hd : 2 ≤ d) (m k : ℤ)
    (hk : dirichletCellMinScale d ≤ k) {a b : Fin d → ℤ}
    (hab : a ≠ b) (hcolor : ∀ i, a i % (3 ^ 4 : ℤ) = b i % (3 ^ 4 : ℤ)) :
    let center (l : Fin d → ℤ) : Vec d := fun i => (3 : ℝ) ^ (m + k - 1) * (l i : ℝ)
    ∀ x ∈ openCube (center a) ((3 : ℝ) ^ (m + k + 2)),
    ∀ y ∈ openCube (center b) ((3 : ℝ) ^ (m + k + 2)),
      Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y) := by
  intro center x hx y hy
  refine le_trans ?_ (localBlock_color_window_separation (3 ^ 4) (by norm_num) hab hcolor
    (zpow_pos (by norm_num) _) hx hy)
  have he : (3 : ℝ) ^ (m + k - 1) * ((3 ^ 4 : ℤ) : ℝ) -
      (3 : ℝ) ^ (m + k + 2) = 18 * ((3 : ℝ) ^ m * (3 : ℝ) ^ k) := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) (m + k) 2,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) m k]
    norm_num
    ring
  rw [he, mul_comm (Real.sqrt (d : ℝ))]
  calc
    _ ≤ (3 : ℝ) ^ m * (3 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (localBlock_childScale_range hd hk).2 (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The parent test windows are separated in a class of residue period
3^(k₂+4) on the parent lattice of side 3^n₁. -/
theorem localBlock_parentColors_separated {d : ℕ} (hd : 2 ≤ d) (m k k1 k2 : ℤ)
    (hk : dirichletCellMinScale d ≤ k) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    {a b : Fin d → ℤ} (hab : a ≠ b)
    (hcolor : ∀ i, a i % ((3 : ℤ) ^ (k2 + 4).toNat) = b i % ((3 : ℤ) ^ (k2 + 4).toNat)) :
    let n1 := m + k + k1
    let n2 := n1 + k2
    let center (l : Fin d → ℤ) : Vec d := fun i => (3 : ℝ) ^ n1 * (l i : ℝ)
    ∀ x ∈ openCube (center a) ((3 : ℝ) ^ (n2 + 3)),
    ∀ y ∈ openCube (center b) ((3 : ℝ) ^ (n2 + 3)),
      Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y) := by
  intro n1 n2 center x hx y hy
  let q := (3 : ℤ) ^ (k2 + 4).toNat
  have hq : 0 < q := by dsimp [q]; positivity
  refine le_trans ?_ (localBlock_color_window_separation q hq hab hcolor
    (zpow_pos (by norm_num) _) hx hy)
  have hq' : (q : ℝ) = (3 : ℝ) ^ (k2 + 4) := by
    dsimp only [q]
    rw [← Int.toNat_of_nonneg (show 0 ≤ k2 + 4 by omega), zpow_natCast]
    push_cast
    rfl
  have hsum : n1 + (k2 + 4) = (n2 + 3) + 1 := by dsimp only [n2]; omega
  rw [hq', ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), hsum,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have hpow : (3 : ℝ) ^ (m + k) ≤ (3 : ℝ) ^ (n2 + 3) :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp only [n2, n1]; omega)
  have hc : Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + k) := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm ((3 : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_right (localBlock_childScale_range hd hk).2 (by positivity)
  linarith only [hc, hpow, zpow_pos (by norm_num : (0 : ℝ) < 3) (n2 + 3)]

end SpontaneousStochasticity.LocalBlock
