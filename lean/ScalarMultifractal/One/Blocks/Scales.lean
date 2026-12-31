module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Ext.IncUpper.Cover
import ScalarMultifractal.ExceptionalLeaves.Interior
import ScalarMultifractal.WeightedRecursion.Averages

/-! # The scales of the blocks and the geometry condition (Section 14.1, Step 2b)

Source: `sections/14b-one.tex:61-64`. Block `j` of a cell `P` consists of the ancestors `U_j`, `Q_j`,
`R_j` of `P` of the scales `-2 - jH`, `r_j = -2 - jH - B` and `r_j - 1 = -2 - (j+1)H`, where
`B = b + 2 + g` and `H = B + 1`. The ancestor of scale `l` of a point `x` is the cube
`cube (latticePt l (cellOf l x)) l`. -/

public section

open Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- `-2 - jH`, the scale of `U_j`; the scale of `P` for `j = k`. -/
@[expose] def blockTop (b g : ℕ) (j : ℕ) : ℤ := -2 - j * (b + g + 3 : ℕ)

/-- `r_j = -2 - jH - B`, the scale of `Q_j`. -/
@[expose] def blockScale (b g : ℕ) (j : ℕ) : ℤ := blockTop b g j - (b + 2 + g : ℕ)

/-- `R_j` is a child of `Q_j`. -/
theorem blockTop_succ (b g j : ℕ) : blockTop b g (j + 1) = blockScale b g j - 1 := by
  simp only [blockScale, blockTop]; push_cast; ring

/-- The cells which contain a point are nested. -/
theorem cube_cellOf_subset {m n : ℤ} (h : m ≤ n) (x : Vec d) :
    cube (latticePt m (cellOf m x)) m ⊆ cube (latticePt n (cellOf n x)) n := by
  induction m, h using Int.leInductionDown with
  | base => exact subset_rfl
  | pred m _ ih => exact (incUpper_child_subset m x).trans ih

/-- `V_j ⊆ U_j` if the cell of the scale of `V_j` is not in the outer layer of `U_j`. -/
private theorem vcube_subset {r o : ℤ} (h : r ≤ o) (x : Vec d) :
    cube (latticePt r (cellOf r x)) o ⊆ cube (latticePt o (cellOf o x)) (o + 1) :=
  WeightedRecursion.cube_subset_cube_succ (cube_cellOf_subset h x (TwoLevel.twoRem_centre_mem_cube _ _))

open Classical in
/-- **The geometry condition.** Among the cells `P` of scale `-2 - kH` of `A_*`, the fraction of
those with more than `k/16` blocks with `V_j ⊄ U_j` is at most `e^{-3k}`, for `g` large. -/
theorem exists_geometry_count (d : ℕ) [NeZero d] : ∃ g : ℕ, ∀ b k : ℕ,
    (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ cube (latticePt (blockScale b g j) (cellOf (blockScale b g j)
            (latticePt (blockTop b g k) y.1))) (blockScale b g j + 2 + b) ⊆
          cube (latticePt (blockTop b g j) (cellOf (blockTop b g j)
            (latticePt (blockTop b g k) y.1))) (blockTop b g j)).card
      then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)) := by
  have hlim : Filter.Tendsto (fun g : ℕ ↦ 2 * (d : ℝ) * (1 / 3 : ℝ) ^ g) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * (d : ℝ))
  obtain ⟨g, hg⟩ := (hlim.eventually_le_const (Real.exp_pos (-64))).exists
  refine ⟨g, fun b k ↦ ?_⟩
  let s := blockTop b g
  have h := ExceptionalLeaves.cellAvg_outer_layers_le (d := d) (n := k) (D := g) (m := s k) (s := s)
    (o := fun j ↦ s j - g) (fun j _ ↦ by simp only [s, blockTop]; push_cast; linarith) (fun _ _ ↦ le_rfl) le_rfl 0
    (k / 16 + 1)
  have h0 : latticePt (s 0) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have hs0 : s 0 = -2 := by simp [s, blockTop]
  rw [h0, hs0] at h
  simp only [zero_add] at h
  refine (dpair_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ ?_).trans (h.trans ?_)
  · by_cases hy : k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ cube (latticePt (blockScale b g j) (cellOf (blockScale b g j)
            (latticePt (blockTop b g k) y.1))) (blockScale b g j + 2 + b) ⊆
          cube (latticePt (blockTop b g j) (cellOf (blockTop b g j)
            (latticePt (blockTop b g k) y.1))) (blockTop b g j)).card
    · rw [ite_eq_left hy, ite_eq_left]
      have hc := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun j : Fin k ↦
        ¬ cube (latticePt (blockScale b g j) (cellOf (blockScale b g j)
            (latticePt (blockTop b g k) y.1))) (blockScale b g j + 2 + b) ⊆
          cube (latticePt (blockTop b g j) (cellOf (blockTop b g j)
            (latticePt (blockTop b g k) y.1))) (blockTop b g j))
        (t := (Finset.range k).filter fun j ↦
          ¬ cube (latticePt (s j - g) (cellOf (s j - g) (latticePt (s k) y.1))) (s j - g + 1) ⊆
            cube (latticePt (s j) (cellOf (s j) (latticePt (s k) y.1))) (s j)) Fin.val
        (fun j hj ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_range.2 j.2, fun hsub ↦ hj.2 ?_⟩
          have he : blockScale b g j + 2 + b = s j - g := by
            simp only [blockScale, s]; push_cast; ring
          rw [he]
          exact (vcube_subset (by lia) _).trans hsub) Fin.val_injective.injOn
      lia
    · rw [ite_eq_right hy]
      exact ite_nonneg zero_le_one le_rfl
  · have hg' : 2 * (d : ℝ) * (3 : ℝ) ^ (-(g : ℤ)) ≤ Real.exp (-64) := by
      rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    calc _ ≤ Real.exp 1 ^ k * Real.exp (-64) ^ (k / 16 + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) k)
            (pow_le_pow_left₀ (by positivity) hg' _) (by positivity) (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : (k : ℝ) ≤ 16 * ((k / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia)
          linarith only [this]

end ScalarMultifractal.One.Blocks
