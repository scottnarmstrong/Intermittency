module

public import ScalarMultifractal.Thin.Block.Tiles
public import ScalarMultifractal.Thin.Trees.LeafTail
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Nest
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.ExceptionalLeaves.Interior

/-! # The number of exceptional leaves (Lemma 9.9, Step 2)

Source: `sections/09-thin.tex:104-106`. A leaf, a cell of scale `-(k + 2)` of `A_* = □_{-2}`, is
exceptional if an enlarged ancestor `x_A + □_{l + 2 + b'}` of one of the scales `l_i`, `i < T`,
`T = ⌊k/(4Δ)⌋`, leaves `A_*`, or if at most `T/2` of its ancestors are good. The sum of the
probabilities over the leaves is at most `C₀ 3^{(d-c)(k+2)}` with `c = 1/(8Δ)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The centre of a cell of `□_{-2}` lies in `□_{-2}`. -/
theorem leaf_mem {n k : ℤ} {y : Fin d → ℤ} (hy : y ∈ cellFin d n k) : latticePt n y ∈ cube 0 k := by
  have h := mem_cellFin.1 hy
  rw [← TwoLevel.two_window_grid_centre_mem_iff (z := (0 : Vec d)), zero_add] at h
  exact h

/-- The enlarged ancestors of the scales `l_i` lie in the enlarged ancestor of a larger scale. -/
private theorem enlarged_subset {z : Vec d} {l j o : ℤ} (hlj : l ≤ j) (hjo : j + 1 ≤ o) :
    cube (latticePt l (cellOf l z)) j ⊆ cube (latticePt o (cellOf o z)) (o + 1) := by
  intro p hp
  have h1 := Metric.mem_closedBall.1 (Cells.closure_cube_subset_closedBall
    (closure_mono (TwoLevel.chainA_cube_subset _ hlj) (Cells.mem_closure_cube_cellOf l z))
    (subset_closure hp))
  have h2 := Cells.mem_closure_cube_cellOf o z
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall] at h2
  have h3 : (3 : ℝ) ^ (j + 1) ≤ 3 ^ o := zpow_le_zpow_right₀ (by norm_num) hjo
  have h4 : (0 : ℝ) < 3 ^ o := by positivity
  rw [zpow_add_one₀ three_ne_zero] at h3
  rw [mem_cube_iff_norm_sub_lt, ← dist_eq_norm, zpow_add_one₀ three_ne_zero]
  have h5 := dist_triangle p z (latticePt o (cellOf o z))
  linarith only [h1, h2, h3, h4, h5]

open Classical in
/-- The fraction of the leaves in the outer layer. -/
private theorem card_boundary_le [NeZero d] {k D : ℕ} (hD : D ≤ k) :
    (((cellFin d (-((k : ℤ) + 2)) (-2)).filter fun y ↦
      ¬cube (latticePt (-2 - D) (cellOf (-2 - D) (latticePt (-((k : ℤ) + 2)) y))) (-2 - D + 1) ⊆
        cube 0 (-2)).card : ℝ) ≤
      4 * d * (3 : ℝ) ^ (-(D : ℤ)) * (cellFin d (-((k : ℤ) + 2)) (-2)).card := by
  let s (j : ℕ) : ℤ := if j = 0 then -2 else -2 - D
  have hs0 : s 0 = -2 := rfl
  have h := ExceptionalLeaves.cellAvg_outer_layers_le (d := d) (n := 1) (D := D)
    (m := -((k : ℤ) + 2)) (s := s) (o := fun _ ↦ -2 - D)
    (fun j _ ↦ by simp [s]) (fun j hj ↦ by obtain rfl : j = 0 := by omega
                                           rw [hs0]) (by simp [s]; lia) 0 1
  simp only [Finset.range_one, dpair_latticePt_zero, zero_add, pow_one] at h
  rw [cellAvg_eq_sum (-((k : ℤ) + 2)) (s 0) fun y ↦ if 1 ≤ (({0} : Finset ℕ).filter fun j ↦
      ¬cube (latticePt (-2 - (D : ℤ)) (cellOf (-2 - D) (latticePt (-((k : ℤ) + 2)) y))) (-2 - D + 1) ⊆
        cube (latticePt (s j) (cellOf (s j) (latticePt (-((k : ℤ) + 2)) y))) (s j)).card
        then (1 : ℝ) else 0, hs0,
    div_le_iff₀ (Nat.cast_pos.2 (card_cellFin_pos d (by lia)))] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have h0 : cellOf (-2) (latticePt (-((k : ℤ) + 2)) y) = 0 :=
    cellOf_eq_of_mem (by rw [dpair_latticePt_zero]; exact leaf_mem hy)
  generalize latticePt (-((k : ℤ) + 2)) y = z at h0
  by_cases hc : cube (latticePt (-2 - (D : ℤ)) (cellOf (-2 - D) z))
      (-2 - D + 1) ⊆ cube 0 (-2)
  · rw [ite_eq_right (not_not.2 hc), ite_eq_right]
    simp [Finset.filter_singleton, hs0, h0, dpair_latticePt_zero, hc]
  · rw [ite_eq_left hc, ite_eq_left]
    simp [Finset.filter_singleton, hs0, h0, dpair_latticePt_zero, hc]

open Classical in
/-- The leaf with the centre `z` is exceptional. -/
@[expose] def leafBad [NeZero d] (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ) (b' : ℕ) (t' : ℝ)
    (S : ℤ → Vec d → Set (ℤ → ShellField d)) (Δ k : ℕ) (z : Vec d) : Set (ℤ → ShellField d) :=
  {ω | (∃ i < k / (4 * Δ), ¬cube (latticePt (level k Δ i) (cellOf (level k Δ i) z))
      (level k Δ i + 2 + b') ⊆ cube 0 (-2)) ∨
    k / (4 * Δ) ≤ 2 * (Finset.univ.filter fun i : Fin (k / (4 * Δ)) ↦
      ¬AncGood γ M b t b' t' S (level k Δ i) z ω).card}

/-- The exponential bounds, in the powers of `3^{-(k+2)}`. -/
private theorem decay_bounds {Δ k : ℕ} (hΔ : 0 < Δ) (b' : ℕ) {D : ℕ} (hD : k ≤ 2 * (D + b' + 3)) :
    Real.exp (-((k / (4 * Δ) : ℕ) : ℝ)) ≤ Real.exp 2 * (3 : ℝ) ^ (-(1 / (8 * (Δ : ℝ)) * ((k : ℝ) + 2))) ∧
      (3 : ℝ) ^ (-(D : ℤ)) ≤ 3 ^ (b' + 4) * (3 : ℝ) ^ (-(1 / (8 * (Δ : ℝ)) * ((k : ℝ) + 2))) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  constructor
  · rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (k : ℝ) / (4 * Δ) ≤ (k / (4 * Δ) : ℕ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (Nat.lt_div_mul_add (a := k) (b := 4 * Δ) (by omega)).le.trans_eq (by ring)
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h3 : Real.log 3 * (1 / (8 * Δ) * ((k : ℝ) + 2)) ≤ 2 * (1 / (8 * Δ) * ((k : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 2 * (1 / (8 * (Δ : ℝ)) * ((k : ℝ) + 2)) = k / (4 * Δ) + 1 / (2 * Δ) := by field_simp; ring
    have h5 : 1 / (2 * (Δ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith only [h1, h3, h4, h5]
  · rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : 1 / (8 * (Δ : ℝ)) * ((k : ℝ) + 2) ≤ 1 / 2 * (k + 2) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by positivity)
    have h2 : (k : ℝ) ≤ 2 * (D + b' + 3) := by exact_mod_cast hD
    push_cast
    linarith only [h1, h2]

/-- **The sum of the probabilities of the exceptional leaves.** -/
theorem exists_sum_measure_leafBad_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (b : ℕ) {t : ℝ} (ht : 0 < t) (b' : ℕ) {t' : ℝ} (ht' : 0 < t') {Δ : ℕ}
    (hΔ : 1 + 9 * √d ≤ 5 / 18 * 3 ^ Δ) (hbΔ : b' + 1 ≤ Δ) :
    ∃ γ₀ C₀ : ℝ, 0 < γ₀ ∧ 0 < C₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (S : ℤ → Vec d → Set (ℤ → ShellField d)) (k : ℕ),
      4 * Δ + 2 * (b' + 3) ≤ k →
      (∀ (r : ℤ) (x : Vec d), -((k : ℤ) + 2) - b - 4 ≤ r → r ≤ -2 → cube x r ⊆ cube 0 0 →
        (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
          MeasurableSet[sigmaLE M (r + 2) U] (S r x)) ∧
        M.P.toMeasure (S r x)ᶜ ≤ ENNReal.ofReal (Real.exp (-12) / 3)) →
      ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2), M.P.toMeasure
          (leafBad γ M b t b' t' S Δ k (latticePt (-((k : ℤ) + 2)) y)) ≤
        ENNReal.ofReal (C₀ * (3 : ℝ) ^ (((d : ℝ) - 1 / (8 * Δ)) * ((k : ℝ) + 2))) := by
  classical
  obtain ⟨γ₀, hγ₀, H⟩ := exists_measure_ancestors_le d hd cstar hc b ht b' ht' hΔ hbΔ
  set A : ℝ := 4 * d * 3 ^ (b' + 4) with hA
  set E : ℝ := (2 * (b' + 2) + 2) * Real.exp 2 with hE
  refine ⟨γ₀, A + E, hγ₀, by positivity, fun γ M hM hR hγ S k hk hS ↦ ?_⟩
  have hΔ0 : 0 < Δ := by omega
  set T := k / (4 * Δ) with hT
  have hT1 : 1 ≤ T := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have hT4 : 4 * (T * Δ) ≤ k := by
    have := Nat.div_mul_le_self k (4 * Δ)
    rw [← hT] at this
    linarith only [this]
  let D := k - k / 4 - b' - 3
  have hDk : D ≤ k := by omega
  have hD2 : k ≤ 2 * (D + b' + 3) := by omega
  obtain ⟨e₁, e₂⟩ := decay_bounds hΔ0 b' hD2
  rw [← hT] at e₁
  set w : ℝ := (3 : ℝ) ^ (-(1 / (8 * (Δ : ℝ)) * ((k : ℝ) + 2))) with hw
  have hw0 : 0 < w := by positivity
  let B (y : Fin d → ℤ) : Prop := ¬cube (latticePt (-2 - D) (cellOf (-2 - D)
    (latticePt (-((k : ℤ) + 2)) y))) (-2 - D + 1) ⊆ cube 0 (-2)
  have hle (y : Fin d → ℤ) (hy : y ∈ cellFin d (-((k : ℤ) + 2)) (-2)) :
      M.P.toMeasure (leafBad γ M b t b' t' S Δ k (latticePt (-((k : ℤ) + 2)) y)) ≤
        ENNReal.ofReal ((if B y then 1 else 0) + E * w) := by
    by_cases hB : B y
    · rw [ite_eq_left hB]
      refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have : 0 ≤ E * w := by positivity
      linarith only [this]
    · rw [ite_eq_right hB, zero_add]
      refine (measure_mono fun ω hω ↦ ?_).trans ((H γ M hM hR hγ S k T hT4 hT1 (by omega) hS _
        (subset_closure (leaf_mem hy))).trans (ENNReal.ofReal_le_ofReal ?_))
      · obtain ⟨i, hi, h⟩ | h := hω
        · refine absurd ((enlarged_subset (by lia) ?_).trans (not_not.1 hB)) h
          have := level_le hi hT4
          have h1 : (D : ℤ) = k - k / 4 - b' - 3 := by omega
          lia
        · exact h
      · rw [hE, mul_assoc]
        exact mul_le_mul_of_nonneg_left e₁ (by positivity)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN : ((cellFin d (-((k : ℤ) + 2)) (-2)).card : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * ((k : ℝ) + 2)) := by
    rw [card_cellFin d (by lia)]
    push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have : ((-2 - -((k : ℤ) + 2)).toNat : ℝ) = k := by
      have : (-2 - -((k : ℤ) + 2)).toNat = k := by lia
      rw [this]
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
  have h1 := card_boundary_le (d := d) hDk
  have h2 : ((((cellFin d (-((k : ℤ) + 2)) (-2)).filter B).card : ℝ)) ≤
      A * w * (cellFin d (-((k : ℤ) + 2)) (-2)).card := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [hA, mul_assoc (4 * (d : ℝ))]
    exact mul_le_mul_of_nonneg_left e₂ (by positivity)
  have h3 : (A + E) * w * (cellFin d (-((k : ℤ) + 2)) (-2)).card ≤
      (A + E) * w * (3 : ℝ) ^ ((d : ℝ) * ((k : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have h4 : (3 : ℝ) ^ (((d : ℝ) - 1 / (8 * Δ)) * ((k : ℝ) + 2)) =
      w * (3 : ℝ) ^ ((d : ℝ) * ((k : ℝ) + 2)) := by
    rw [hw, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h4, ← mul_assoc (A + E) w]
  refine le_trans ?_ h3
  linarith only [h2]

end ScalarMultifractal.Thin.Trees
