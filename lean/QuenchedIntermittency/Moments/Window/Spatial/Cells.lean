module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# Proposition 5.4(b), Step 1: the cells of an inner cube

The cells `Q = y + □_n`, `y ∈ 3^n ℤ^d ∩ I_w`, of the inner cube `I_w = x_w + □_{l-2}` of a window `w`, as the index set
`{z | 3^n z ∈ I_w}` of the statements, against the index set `cellIndex d n (l - 2)` of the cell moment
`windowCellMoment` (cells `x_w + 3^n z + □_n`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Root

namespace QuenchedIntermittency.Moments

variable {d : ℕ}

/-- The centre of a window of scale `l ≥ n + 2` is `3^n z₀` for an integer vector `z₀`. -/
theorem qiwinB2_centre_lattice {n : ℤ} (w : Window d) (hn : n + 2 ≤ w.scale) :
    ∃ z₀ : Fin d → ℤ, latticePt n z₀ = w.centre := by
  obtain ⟨z₁, hz₁⟩ := w.centre_mem
  obtain ⟨k, hk⟩ := Int.le.dest (show n ≤ w.scale - 2 by omega)
  refine ⟨fun i ↦ 3 ^ k * z₁ i, ?_⟩
  rw [hz₁]
  funext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2

/-- The cell centres of the window as a translate of the lattice: `3^n (z + z₀) = x_w + 3^n z`. -/
theorem qiwinB2_latticePt_add {n : ℤ} (w : Window d) {z₀ : Fin d → ℤ} (hz₀ : latticePt n z₀ = w.centre)
    (z : Fin d → ℤ) : latticePt n (z + z₀) = w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ) := by
  rw [← hz₀]
  funext i
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The cell index set of the inner cube is the translate of `cellIndex d n (l - 2)` by `z₀`. -/
theorem qiwinB2_cellAvg_eq {n : ℤ} (w : Window d) {z₀ : Fin d → ℤ} (hz₀ : latticePt n z₀ = w.centre)
    (g : (Fin d → ℤ) → ℝ) :
    cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)} (fun z ↦ g z) =
      (∑ᶠ z ∈ cellIndex d n (w.scale - 2), g (z + z₀)) / (cellIndex d n (w.scale - 2)).ncard := by
  set S := {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)} with hS
  have hmem : ∀ z, z + z₀ ∈ S ↔ z ∈ cellIndex d n (w.scale - 2) := fun z ↦ by
    have h1 : latticePt n (z + z₀) - w.centre = (3 : ℝ) ^ n • fun i ↦ (z i : ℝ) := by
      rw [qiwinB2_latticePt_add w hz₀, add_sub_cancel_left]
    rw [hS, Set.mem_ofPred_eq, mem_cube_iff_norm_sub_lt, h1, cellIndex, Set.mem_ofPred_eq, ← cube_zero_eq,
      mem_cube_iff_norm_sub_lt, sub_zero]
  let e : cellIndex d n (w.scale - 2) ≃ S :=
    { toFun := fun z ↦ ⟨z.1 + z₀, (hmem _).2 z.2⟩
      invFun := fun y ↦ ⟨y.1 - z₀, (hmem _).1 (by simp)⟩
      left_inv := fun z ↦ by simp
      right_inv := fun y ↦ by simp }
  have hc : Nat.card S = (cellIndex d n (w.scale - 2)).ncard :=
    (Nat.card_congr e.symm).trans (Nat.card_coe_set_eq _)
  rw [cellAvg, hc]
  congr 1
  exact ((finsum_comp_equiv e (f := fun y : S ↦ g y)).symm).trans
    (finsum_set_coe_eq_finsum_mem (f := fun z ↦ g (z + z₀)) (cellIndex d n (w.scale - 2)))

/-- `|y|^p ≤ d^p ∑_j |y_j|^p` for `p ≥ 1`. -/
theorem qiwinB2_vecNorm_rpow_le [NeZero d] (y : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    vecNorm y ^ p ≤ (d : ℝ) ^ p * ∑ j, |y j| ^ p := by
  have h1 : vecNorm y ≤ ∑ j, |y j| := by
    rw [vecNorm, EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ |y j|)
      fun j _ ↦ abs_nonneg _
  have h2 := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d)) y hp
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  calc vecNorm y ^ p ≤ (∑ j, |y j|) ^ p :=
        Real.rpow_le_rpow (vecNorm_nonneg _) h1 (zero_le_one.trans hp)
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
