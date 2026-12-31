module

public import IntermittentField.Exponents.Joining.Main.Tiling
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Joining, Step 2: the points `z_*` and their multiplicity (08:226)

For a child `v = (I, 3^{-N₁-2} z, -N₁)` of the base window, `exjmain_zs k z` is a point of `3^{-N₁+k}ℤ^d` (divided by
`3^{-N₁+k}`) nearest to the centre of `v` in `|·|_∞`, namely `z_* = 3^{-N₁+k} exjmain_zs k z` (`exjmain_zs_dist`); the
inner cube of `v` lies in the inner cube of the base window (`exjmain_child_cube`); at most `3^{(k+2)d}` children have
the same `z_*` (`exjmain_zs_card`), which is the multiplicity `(2R_0/3^{L-2})^d` of the paper.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The index of the point `z_*` nearest to the centre of the child `z`, in units of `3^{-N₁+k}`. -/
def exjmain_zs (k : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ (z i + ((3 : ℤ) ^ (k + 2) - 1) / 2) / 3 ^ (k + 2)

private theorem exjmain_zs_bounds (k : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    -(((3 : ℤ) ^ (k + 2) - 1) / 2) ≤ z i - 3 ^ (k + 2) * exjmain_zs k z i ∧
      z i - 3 ^ (k + 2) * exjmain_zs k z i ≤ ((3 : ℤ) ^ (k + 2) - 1) / 2 := by
  have hA : 0 < (3 : ℤ) ^ (k + 2) := by positivity
  have hodd : (3 : ℤ) ^ (k + 2) = 2 * (((3 : ℤ) ^ (k + 2) - 1) / 2) + 1 := by
    have := Int.odd_iff.1 (Odd.pow (show Odd (3 : ℤ) by decide) : Odd ((3 : ℤ) ^ (k + 2)))
    omega
  have h1 := Int.emod_add_mul_ediv (z i + ((3 : ℤ) ^ (k + 2) - 1) / 2) (3 ^ (k + 2))
  have h2 := Int.emod_nonneg (z i + ((3 : ℤ) ^ (k + 2) - 1) / 2) hA.ne'
  have h3 := Int.emod_lt_of_pos (z i + ((3 : ℤ) ^ (k + 2) - 1) / 2) hA
  unfold exjmain_zs
  constructor <;> nlinarith

/-- The centre of a child of the base window. -/
private theorem exjmain_centre (N₁ : ℤ) (h₁ : 2 ≤ N₁) (z : Fin d → ℤ) (i : Fin d) :
    (childWindow N₁.toNat (baseWindow d 0) z).centre i = (3 : ℝ) ^ (-N₁ - 2) * z i := by
  simp only [childWindow, baseWindow, Pi.smul_apply, smul_eq_mul, zero_add,
    Int.toNat_of_nonneg (by omega : 0 ≤ N₁)]
  rw [zero_sub]

theorem exjmain_zs_dist {N₁ : ℤ} (h₁ : 2 ≤ N₁) (k : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    |(childWindow N₁.toNat (baseWindow d 0) z).centre i - (3 : ℝ) ^ (-N₁ + k) * exjmain_zs k z i| ≤
      (3 : ℝ) ^ (-N₁ + k) / 2 := by
  obtain ⟨hl, hu⟩ := exjmain_zs_bounds k z i
  rw [exjmain_centre N₁ h₁]
  have hA : (3 : ℝ) ^ (-N₁ + k) = (3 : ℝ) ^ (-N₁ - 2) * 3 ^ (k + 2) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  have hodd : (3 : ℤ) ^ (k + 2) = 2 * (((3 : ℤ) ^ (k + 2) - 1) / 2) + 1 := by
    have := Int.odd_iff.1 (Odd.pow (show Odd (3 : ℤ) by decide) : Odd ((3 : ℤ) ^ (k + 2)))
    omega
  have hl' : -(((3 : ℝ) ^ (k + 2) - 1) / 2) ≤ (z i : ℝ) - 3 ^ (k + 2) * exjmain_zs k z i := by
    have := (Int.cast_le (R := ℝ)).2 hl
    have h2 : (((3 : ℤ) ^ (k + 2) - 1) / 2 : ℤ) = (((3 : ℝ) ^ (k + 2) - 1) / 2) := by
      have := congrArg (Int.cast (R := ℝ)) hodd
      push_cast at this ⊢
      linarith
    push_cast at this
    rw [h2] at this
    linarith
  have hu' : (z i : ℝ) - 3 ^ (k + 2) * exjmain_zs k z i ≤ ((3 : ℝ) ^ (k + 2) - 1) / 2 := by
    have := (Int.cast_le (R := ℝ)).2 hu
    have h2 : (((3 : ℤ) ^ (k + 2) - 1) / 2 : ℤ) = (((3 : ℝ) ^ (k + 2) - 1) / 2) := by
      have := congrArg (Int.cast (R := ℝ)) hodd
      push_cast at this ⊢
      linarith
    push_cast at this
    rw [h2] at this
    linarith
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (-N₁ - 2) := zpow_pos (by norm_num) _
  rw [hA, abs_le]
  constructor <;> nlinarith

theorem exjmain_child_cube {N₁ : ℤ} (h₁ : 2 ≤ N₁) {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 N₁.toNat) :
    cube (childWindow N₁.toNat (baseWindow d 0) z).centre (-N₁ - 2) ⊆ cube 0 (-2) := by
  intro y hy
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  set c := (childWindow N₁.toNat (baseWindow d 0) z).centre with hcdef
  have hT : (3 : ℝ) ^ (-N₁ - 2) * 3 ^ N₁.toNat = 3 ^ (-2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega : 0 ≤ N₁)]
    congr 1
    ring
  have hT0 : (0 : ℝ) < (3 : ℝ) ^ (-N₁ - 2) := zpow_pos (by norm_num) _
  have hc : ‖c‖ ≤ (3 : ℝ) ^ (-2 : ℤ) / 2 - (3 : ℝ) ^ (-N₁ - 2) / 2 := by
    refine (pi_norm_le_iff_of_nonneg ?_).2 fun i ↦ ?_
    · have h3 : (3 : ℝ) ^ (-N₁ - 2) ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact sub_nonneg.2 (div_le_div_of_nonneg_right h3 (by norm_num))
    · rw [Real.norm_eq_abs, hcdef, exjmain_centre N₁ h₁, abs_mul, abs_of_pos hT0]
      have h := mem_openCubeSet_originCube_iff.1 hz i
      simp only [zpow_zero, one_smul, zpow_natCast] at h
      have h2 : 2 * z i < 3 ^ N₁.toNat ∧ -(3 ^ N₁.toNat) < 2 * z i := by
        constructor
        · have : ((2 * z i : ℤ) : ℝ) < ((3 ^ N₁.toNat : ℤ) : ℝ) := by push_cast; linarith [h.2]
          exact_mod_cast this
        · have : ((-(3 ^ N₁.toNat) : ℤ) : ℝ) < ((2 * z i : ℤ) : ℝ) := by push_cast; linarith [h.1]
          exact_mod_cast this
      have h4 : (2 : ℤ) * z i ≤ 3 ^ N₁.toNat - 1 ∧ -(3 ^ N₁.toNat - 1) ≤ 2 * z i := by
        have hodd := Int.odd_iff.1 (Odd.pow (show Odd (3 : ℤ) by decide) : Odd ((3 : ℤ) ^ N₁.toNat))
        omega
      have h5 : |(z i : ℝ)| ≤ ((3 : ℝ) ^ N₁.toNat - 1) / 2 := by
        rw [abs_le]
        have a := (Int.cast_le (R := ℝ)).2 h4.1
        have b := (Int.cast_le (R := ℝ)).2 h4.2
        push_cast at a b
        constructor <;> linarith
      calc (3 : ℝ) ^ (-N₁ - 2) * |(z i : ℝ)| ≤ 3 ^ (-N₁ - 2) * (((3 : ℝ) ^ N₁.toNat - 1) / 2) :=
            mul_le_mul_of_nonneg_left h5 hT0.le
        _ = _ := by rw [mul_div_assoc', mul_sub, hT]; ring
  have := norm_le_insert' y c
  calc ‖y - 0‖ ≤ ‖c‖ + ‖y - c‖ := by simpa using this
    _ < _ := by linarith

/-- At most `3^{(k+2)d}` children have the same `z_*`. -/
theorem exjmain_zs_card (k : ℕ) (s : Finset (Fin d → ℤ)) (m : Fin d → ℤ) :
    (s.filter fun z ↦ exjmain_zs k z = m).card ≤ 3 ^ ((k + 2) * d) := by
  classical
  have hodd : (3 : ℤ) ^ (k + 2) = 2 * (((3 : ℤ) ^ (k + 2) - 1) / 2) + 1 := by
    have := Int.odd_iff.1 (Odd.pow (show Odd (3 : ℤ) by decide) : Odd ((3 : ℤ) ^ (k + 2)))
    omega
  set B : ℤ := ((3 : ℤ) ^ (k + 2) - 1) / 2 with hB
  have hbox : (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B).card = 3 ^ ((k + 2) * d) := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show B + 1 - -B = ((3 ^ (k + 2) : ℕ) : ℤ) by push_cast; omega, Int.toNat_natCast, ← pow_mul]
  rw [← hbox]
  refine Finset.card_le_card_of_injOn (fun z i ↦ z i - 3 ^ (k + 2) * m i) (fun z hz ↦ ?_) (fun z _ z' _ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    obtain ⟨h1, h2⟩ := exjmain_zs_bounds k z i
    rw [hz.2] at h1 h2
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  · funext i
    have := congrFun h i
    simp only at this
    linarith

end IntermittentField
