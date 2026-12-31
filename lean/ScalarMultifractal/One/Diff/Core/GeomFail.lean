module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Root.Defs.Expansion
public import ScalarMultifractal.One.Diff.Core.TraceSum
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.ExceptionalLeaves.Interior
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.WeightedRecursion.Averages

/-! # The geometry of the blocks as a core event

Source: `sections/14b-one.tex:480`, `:505`. The fraction of the cells `I` of a cell `U` for which more than `M'/8`
blocks of the super-block have `V_j ⊄ U_j` is at most `e^{-3M}`, if `g` is large. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField ScalarMultifractal.Cells
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The scale `-2 - r - j H` of the cell `U_j`. -/
@[expose] def BlockGrid.outer (G : BlockGrid) (j : ℕ) : ℤ := -2 - G.r - j * G.H

/-- `V_j ⊆ U_j`, for the cube `V_j = 3^{b+2} Q_j`. -/
@[expose] def BlockGrid.Inner (G : BlockGrid) (j : ℕ) (x : Vec d) : Prop :=
  cube (cellCentre (G.test j) x) (G.test j + 2 + G.b) ⊆ cube (cellCentre (G.outer j) x) (G.outer j)

theorem BlockGrid.test_eq_outer (G : BlockGrid) (j : ℕ) : G.test j = G.outer j - (G.b + 2 + G.g) := rfl

open Classical in
/-- More than `M'/8` blocks `j ∈ J_t` have `V_j ⊄ U_j`. -/
@[expose] def GeomBad (G : BlockGrid) (t : ℕ) (x : Vec d) : Prop :=
  ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ¬ G.Inner j x).card

/-- `{Y^geom_t = 1}`, which is the whole space or empty. -/
@[expose] def geomFail (G : BlockGrid) (t : ℕ) (x : Vec d) : Set (ℤ → ShellField d) := {_ω | GeomBad G t x}

theorem geomFail_congr (G : BlockGrid) (t : ℕ) {x y : Vec d} (h : cellOf (G.buf t) x = cellOf (G.buf t) y) :
    geomFail G t x = geomFail G t y := by
  classical
  suffices h3 : ((G.blocks t).filter fun j ↦ ¬ G.Inner j x) = (G.blocks t).filter fun j ↦ ¬ G.Inner j y by
    rw [geomFail, geomFail, GeomBad, GeomBad, h3]
  refine Finset.filter_congr fun j hj ↦ ?_
  have h0 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  have h1 := G.buf_le_test hj
  have h2 := G.test_eq_outer j
  rw [BlockGrid.Inner, BlockGrid.Inner, cellCentre, cellCentre, ivbal_cellOf_mono (by lia) h,
    ivbal_cellOf_mono (n := G.outer j) (by lia) h, cellCentre, cellCentre]

theorem measurableSet_geomFail (G : BlockGrid) (t : ℕ) (x : Vec d) (m : MeasurableSpace (ℤ → ShellField d)) :
    MeasurableSet (geomFail G t x) := MeasurableSet.const _

open Classical in
/-- The outer layers of the blocks of a super-block. -/
private theorem exists_layer_count (d : ℕ) [NeZero d] : ∃ g₀ : ℕ, ∀ G : BlockGrid, g₀ ≤ G.g →
    10 * G.s₁ ≤ G.M → ∀ (t : ℕ) (z : Fin d → ℤ),
    cellAvg (cellIndex d (G.top t - 2 - (G.M * G.H : ℕ)) (G.top t - 2)) (fun y ↦
      if GeomBad G t (latticePt (G.top t - 2) z + latticePt (G.top t - 2 - (G.M * G.H : ℕ)) y.1)
        then (1 : ℝ) else 0) ≤ Real.exp (-(3 * G.M)) := by
  classical
  have hlim : Filter.Tendsto (fun g : ℕ ↦ 2 * (d : ℝ) * (1 / 3 : ℝ) ^ g) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * (d : ℝ))
  obtain ⟨g₀, hg₀⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const (Real.exp_pos (-64)))
  refine ⟨g₀, fun G hg hs t z ↦ ?_⟩
  let s : ℕ → ℤ := fun j ↦ G.top t - 2 - j * G.H
  have hH : (G.H : ℤ) = G.b + G.g + 3 := by simp [BlockGrid.H]
  have h := ExceptionalLeaves.cellAvg_outer_layers_le (d := d) (n := G.M) (D := G.g) (m := s G.M) (s := s)
    (o := fun j ↦ s j - G.g) (fun j _ ↦ by simp only [s]; push_cast; linarith) (fun _ _ ↦ le_rfl) le_rfl z
    (G.M / 16 + 1)
  have hs0 : s 0 = G.top t - 2 := by simp [s]
  have hsM : s G.M = G.top t - 2 - (G.M * G.H : ℕ) := by simp only [s]; push_cast; ring
  rw [hs0, hsM] at h
  have houter (j : ℕ) : G.outer (t * G.M + j) = s j := by
    simp only [s, BlockGrid.outer, BlockGrid.top]; push_cast; ring
  refine (dpair_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ ?_).trans (h.trans ?_)
  · set x := latticePt (G.top t - 2) z + latticePt (G.top t - 2 - (G.M * G.H : ℕ)) y.1 with hx
    by_cases hω : GeomBad G t x
    swap
    · rw [ite_eq_right hω]; exact ite_nonneg zero_le_one le_rfl
    rw [ite_eq_left hω]
    replace hω : ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ¬ G.Inner j x).card := hω
    have hc : ((G.blocks t).filter fun j ↦ ¬ G.Inner j x).card ≤ ((Finset.range G.M).filter fun j ↦
        ¬ cube (latticePt (s j - G.g) (cellOf (s j - G.g) x)) (s j - G.g + 1) ⊆
          cube (latticePt (s j) (cellOf (s j) x)) (s j)).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ j - t * G.M) (fun j hj ↦ ?_) fun i hi j hj hij ↦ ?_
      · obtain ⟨hj, hn⟩ := Finset.mem_filter.1 hj
        have hj' := Finset.mem_Ico.1 hj
        rw [add_one_mul] at hj'
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show t * G.M ≤ j by lia)
        beta_reduce
        rw [Nat.add_sub_cancel_left]
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by lia), fun hsub ↦ hn ?_⟩)
        have e1 := G.test_eq_outer (t * G.M + i)
        have e2 : G.test (t * G.M + i) + 2 + G.b = s i - G.g := by rw [e1, houter]; ring
        rw [BlockGrid.Inner, e2, houter]
        exact (WeightedRecursion.cube_subset_cube_succ (Blocks.cube_cellOf_subset (n := s i - G.g)
          (by rw [e1, houter]; lia) x (TwoLevel.twoRem_centre_mem_cube _ _))).trans hsub
      · have hi' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1).1
        have hj' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).1
        simp only at hij
        lia
    rw [G.card_blocks, div_lt_iff₀ (by norm_num)] at hω
    have h1 : G.M - 3 * G.s₁ < ((G.blocks t).filter fun j ↦ ¬ G.Inner j x).card * 8 := by exact_mod_cast hω
    rw [ite_eq_left (by lia)]
  · have hg' : 2 * (d : ℝ) * (3 : ℝ) ^ (-(G.g : ℤ)) ≤ Real.exp (-64) := by
      have := hg₀ _ hg
      rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    calc _ ≤ Real.exp 1 ^ G.M * Real.exp (-64) ^ (G.M / 16 + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) _)
            (pow_le_pow_left₀ (by positivity) hg' _) (by positivity) (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : (G.M : ℝ) ≤ 16 * ((G.M / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia)
          linarith only [this]

/-- **The count of the geometry**: the number of the cells `I` of `U` with `Y^geom_t(I) = 1`. -/
theorem exists_geomFail_sum_le (d : ℕ) [NeZero d] : ∃ g₀ : ℕ, ∀ G : BlockGrid, g₀ ≤ G.g → 1 ≤ G.s₁ →
    10 * G.s₁ ≤ G.M → ∀ (M : ABKModel d) (t : ℕ) (z : Fin d → ℤ),
    ∫⁻ ω, ∑ I ∈ cubeCells z (G.top t - 2) (G.top t - 2 - (G.M * G.H : ℕ)) (by lia),
        (cellFail (geomFail G) t I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal ((3 : ℝ) ^ (d * (G.M * G.H : ℕ) : ℝ) * Real.exp (-(3 * G.M))) := by
  classical
  obtain ⟨g₀, H⟩ := exists_layer_count d
  refine ⟨g₀, fun G hg hs1 hs M t z ↦ ?_⟩
  set L := G.top t - 2
  set N := G.M * G.H with hN
  have hle : L - (N : ℤ) ≤ L := by lia
  have hfin := finite_cellIndex d (L - (N : ℤ)) L
  have hLb : L - (N : ℤ) ≤ G.buf t := by
    have h1 := G.top_succ_add_le hs1 t
    have h2 : L - (N : ℤ) = G.top (t + 1) - 2 := by simp only [L, N, BlockGrid.top]; push_cast; ring
    lia
  have hcell (ω : ℤ → ShellField d) (y : Fin d → ℤ) :
      (cellFail (geomFail G) t (cube (latticePt L z + latticePt (L - N) y) (L - N))).indicator 1 ω =
        if GeomBad G t (latticePt L z + latticePt (L - N) y) then (1 : ℝ≥0∞) else 0 := by
    obtain ⟨u, hu⟩ : ∃ u, latticePt L z + latticePt (L - N) y = latticePt (L - N) u :=
      ⟨_, latticePt_add_latticePt hle z y⟩
    rw [hu, cellFail_eq (G := G) (fun t _ _ h ↦ geomFail_congr G t h) hLb (TwoLevel.twoRem_centre_mem_cube _ _)]
    rfl
  have hsum (ω : ℤ → ShellField d) : ∑ I ∈ cubeCells z L (L - (N : ℤ)) hle,
      (cellFail (geomFail G) t I).indicator 1 ω = ENNReal.ofReal (∑ y ∈ hfin.toFinset,
        if GeomBad G t (latticePt L z + latticePt (L - N) y) then (1 : ℝ) else 0) := by
    rw [sum_cubeCells, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hcell]; split_ifs <;> simp
  refine (lintegral_congr hsum).trans_le ?_
  rw [lintegral_const, measure_univ, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := H G hg hs t z
  have hcard : (Nat.card (cellIndex d (L - (N : ℤ)) L) : ℝ) = (3 : ℝ) ^ (d * N : ℝ) := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hle, show (L - (L - (N : ℤ))).toNat = N by lia,
      ← Nat.cast_mul, Real.rpow_natCast]
    push_cast; rfl
  rw [cellAvg, hcard, div_le_iff₀ (by positivity)] at h
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) h
  rw [finsum_set_coe_eq_finsum_mem (cellIndex d (L - (N : ℤ)) L) (f := fun y ↦
    if GeomBad G t (latticePt L z + latticePt (L - N) y) then (1 : ℝ) else 0), finsum_mem_eq_finite_toFinset_sum _ hfin]

end ScalarMultifractal.One.Diff.Core
