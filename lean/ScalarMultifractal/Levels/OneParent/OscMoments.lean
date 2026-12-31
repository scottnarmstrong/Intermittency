module

public import ScalarMultifractal.Levels.OneParent.CellMoments
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Inviscid.Cells.Bound
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import ScalarMultifractal.Levels.LOne.Poincare

/-!
# Moments of the `L¹` oscillations in the cells

Source: `sections/07-levels.tex:109` (proof of Proposition 7.5, Step 3: the series for `M₁(9G; u)`). The first `N`
depths of the series are bounded by moments of cell averages of the gradient, the others by a pointwise bound.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open ScalarMultifractal.Levels.LOne

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- `(r + 1) (2/3)^r ≤ 4 (5/6)^r`. -/
private theorem succ_mul_pow_le (r : ℕ) : ((r : ℝ) + 1) * (2 / 3) ^ r ≤ 4 * (5 / 6) ^ r := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 4 by norm_num) r
  have h2 : ((2 : ℝ) / 3) ^ r * (1 + 1 / 4) ^ r = (5 / 6) ^ r := by
    rw [← mul_pow]
    norm_num
  rw [← h2]
  have h3 : (r : ℝ) + 1 ≤ 4 * (1 + 1 / 4) ^ r := by linarith
  calc ((r : ℝ) + 1) * (2 / 3) ^ r ≤ (4 * (1 + 1 / 4) ^ r) * (2 / 3) ^ r := by gcongr
    _ = _ := by ring

/-- The series of the projections, cut at the depth `N`. -/
private theorem tsum_le_of_tail {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j) (h2 : ∀ j ≤ 2, P j ≤ P 2)
    (hs : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * P j) {N : ℕ} {T : ℝ}
    (ht : ∀ r, N ≤ r → P (r + 2) ≤ T * 2 ^ r) :
    ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * P j ≤
      3 * (∑ r ∈ Finset.range N, ((r : ℝ) + 1) * (1 / 3) ^ r * P (r + 2) + 24 * ((5 / 6) ^ N * T)) := by
  have e (j : ℕ) : (3 : ℝ) ^ (-(j : ℤ)) = (1 / 3) ^ j := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  simp only [e] at hs ⊢
  set b : ℕ → ℝ := fun r ↦ ((r : ℝ) + 1) * (1 / 3) ^ r * P (r + 2) with hb
  have hb0 (r : ℕ) : 0 ≤ b r := mul_nonneg (by positivity) (hP _)
  have hs2 := (summable_nat_add_iff 2).2 hs
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le hb0 (fun r ↦ ?_) (hs2.mul_left 9)
    have h3 : (0 : ℝ) ≤ (1 / 3) ^ r * P (r + 2) := mul_nonneg (by positivity) (hP _)
    simp only [hb]
    push_cast
    rw [pow_add]
    nlinarith
  have hle : ∑' j : ℕ, ((j : ℝ) + 1) * (1 / 3) ^ j * P j ≤ 3 * ∑' r, b r := by
    rw [← hs.sum_add_tsum_nat_add 2]
    have h3 : ∑' r : ℕ, (((r + 2 : ℕ) : ℝ) + 1) * (1 / 3) ^ (r + 2) * P (r + 2) ≤ ∑' r, b r := by
      refine hs2.tsum_le_tsum (fun r ↦ ?_) hbs
      have h3 : (0 : ℝ) ≤ (1 / 3) ^ r * P (r + 2) := mul_nonneg (by positivity) (hP _)
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      simp only [hb]
      push_cast
      rw [pow_add]
      nlinarith [mul_nonneg hr h3]
    have h4 : P 2 ≤ ∑' r, b r := by
      refine le_trans (le_of_eq ?_) (hbs.le_tsum 0 fun r _ ↦ hb0 r)
      simp [hb]
    have h5 := h2 0 (by norm_num)
    have h6 := h2 1 (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine (add_le_add_right h3 _).trans ?_
    norm_num
    linarith [hP 1]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← hbs.sum_add_tsum_nat_add N]
  refine add_le_add_right ?_ _
  have hg : Summable fun r : ℕ ↦ 4 * ((5 / 6 : ℝ) ^ N * T) * (5 / 6) ^ r :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (((summable_nat_add_iff N).2 hbs).tsum_le_tsum (fun r ↦ ?_) hg).trans (le_of_eq ?_)
  · have h3 := ht (r + N) (by omega)
    have h4 := succ_mul_pow_le (r + N)
    have hT : 0 ≤ T := by
      have := (hP _).trans h3
      exact nonneg_of_mul_nonneg_left this (by positivity)
    calc b (r + N) ≤ (((r + N : ℕ) : ℝ) + 1) * (1 / 3) ^ (r + N) * (T * 2 ^ (r + N)) := by simp only [hb]; gcongr
      _ = (((r + N : ℕ) : ℝ) + 1) * (2 / 3) ^ (r + N) * T := by
          rw [show (2 / 3 : ℝ) = 1 / 3 * 2 by norm_num, mul_pow]; ring
      _ ≤ 4 * (5 / 6) ^ (r + N) * T := by gcongr
      _ = _ := by rw [pow_add]; ring
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring

/-- The power of a sum of `N + 1` numbers. -/
private theorem rpow_sum_add_le {p : ℝ} (hp : 1 ≤ p) (N : ℕ) {b : ℕ → ℝ} (hb : ∀ r, 0 ≤ b r) {t : ℝ} (ht : 0 ≤ t) :
    (∑ r ∈ Finset.range N, b r + t) ^ p ≤ ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, b r ^ p + t ^ p) := by
  let f : ℕ → ℝ := fun r ↦ if r < N then b r else t
  have hf (r) : 0 ≤ f r := by simp only [f]; split_ifs; exacts [hb r, ht]
  have h1 : ∑ r ∈ Finset.range (N + 1), f r = ∑ r ∈ Finset.range N, b r + t := by
    rw [Finset.sum_range_succ]
    simp only [f, lt_irrefl, ite_false]
    exact congrArg (· + t) (Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.1 hr])
  have h2 : ∑ r ∈ Finset.range (N + 1), f r ^ p = ∑ r ∈ Finset.range N, b r ^ p + t ^ p := by
    rw [Finset.sum_range_succ]
    simp only [f, lt_irrefl, ite_false]
    exact congrArg (· + t ^ p) (Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.1 hr])
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range (N + 1)) hp fun r _ ↦ hf r
  rw [h1, h2, Finset.card_range] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hb r) _) (Real.rpow_nonneg ht _)))
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)

/-- **The moments of the `L¹` oscillations.** -/
theorem exists_cellAvg_oscillationOne_rpow_le (d : ℕ) [NeZero d] {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (u : H1Function (cube (0 : Vec d) 0)) {n v : ℤ}, n + 2 ≤ v → ∀ z : Fin d → ℤ, cube (latticePt v z) (v + 1) ⊆ cube 0 0 →
    ∀ (N : ℕ) (T : ℝ) (X : ℕ → ℝ), 0 ≤ T →
    (∀ r < N, ∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v →
      (cellAvg (lowCellsOf (n - r) v z') fun i ↦ vecNorm (volumeAverageVec (cube (latticePt (n - r) i) (n - r)) u.grad) ^ p) ≤ X r) →
    (∀ r : ℕ, N ≤ r → ∀ y : Vec d, cube y (n - r) ⊆ cube (latticePt v z) (v + 1) →
      vecNorm (volumeAverageVec (cube y (n - r)) u.grad) ≤ T * 2 ^ r) →
    (cellAvg (lowCellsOf n v z) fun i ↦ oscillationOne (cube (latticePt n i) (n + 2)) (n + 2) u.toFun ^ p) ≤
      C * ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * X r + ((5 / 6) ^ N * T) ^ p) := by
  obtain ⟨C₀, hC₀, H⟩ := oscillationOne_le_tsum_projNorm d
  have hp0 : 0 < p := by linarith
  set A : ℝ := (3 * C₀) ^ p with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A * (3 ^ d + 24 ^ p) + 1, by have : 0 ≤ A * (3 ^ d + 24 ^ p) := by positivity
                                       linarith, fun u n v hnv z hz N T X hT hX ht ↦ ?_⟩
  have hfin := lowCellsOf_finite (by omega : n ≤ v) z
  set t := 24 * ((5 / 6 : ℝ) ^ N * T) with htd
  have ht0 : 0 ≤ t := by positivity
  have h3v : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  -- one cell
  have hone (i : lowCellsOf n v z) : oscillationOne (cube (latticePt n i.1) (n + 2)) (n + 2) u.toFun ^ p ≤
      A * ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * projNorm (latticePt n i.1) (n + 2) u.grad (r + 2) ^ p + t ^ p) := by
    have hi := mem_cube_iff_norm_sub_lt.1 (show latticePt n i.1 ∈ cube (latticePt v z) v from i.2)
    have hsub : cube (latticePt n i.1) (n + 2) ⊆ cube (latticePt v z) (v + 1) := fun x hx ↦ by
      rw [mem_cube_iff_norm_sub_lt] at hx ⊢
      have h1 : (3 : ℝ) ^ (n + 2) ≤ (3 : ℝ) ^ v := zpow_le_zpow_right₀ (by norm_num) hnv
      have h2 := norm_add_le (x - latticePt n i.1) (latticePt n i.1 - latticePt v z)
      rw [sub_add_sub_cancel] at h2
      rw [zpow_add_one₀ three_ne_zero]
      linarith
    obtain ⟨hs, hle⟩ := H (latticePt n i.1) (n + 2) (u.restrict (cube_isDomain _ _).1 (hsub.trans hz))
    change oscillationOne (cube (latticePt n i.1) (n + 2)) (n + 2) u.toFun ≤ _ at hle
    have hint (a : Fin d) : IntegrableOn (fun x ↦ u.grad x a) (cube (latticePt n i.1) (n + 2)) := by
      have : IsFiniteMeasure (volume.restrict (cube (latticePt n i.1) (n + 2))) := isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
      exact ((u.gradMemL2 a).mono_measure (Measure.restrict_mono (hsub.trans hz) le_rfl)).integrable one_le_two
    have h1 := tsum_le_of_tail (fun j ↦ projNorm_nonneg (latticePt n i.1) (n + 2) u.grad j) (fun j hj ↦ projNorm_le_two hint hj) hs (T := T) (N := N)
      fun r hr ↦ by
        unfold projNorm
        rw [show n + 2 - ((r + 2 : ℕ) : ℤ) = n - r by push_cast; ring]
        exact ivcells_cellAvg_le (by positivity) fun y ↦ ht r hr _ ((cell_subset (by omega) _ y.2).trans hsub)
    have h2 : 0 ≤ ∑ r ∈ Finset.range N, ((r : ℝ) + 1) * (1 / 3) ^ r * projNorm (latticePt n i.1) (n + 2) u.grad (r + 2) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (projNorm_nonneg ..)
    have h4 := hle.trans (mul_le_mul_of_nonneg_left h1 hC₀.le)
    rw [← mul_assoc, mul_comm C₀] at h4
    refine (Real.rpow_le_rpow (oscillationOne_nonneg _ _ _) h4 hp0.le).trans ?_
    rw [Real.mul_rpow (by positivity) (add_nonneg h2 ht0), ← hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((rpow_sum_add_le hp N (fun r ↦ mul_nonneg (by positivity) (projNorm_nonneg ..)) ht0).trans (le_of_eq ?_)) hA0.le
    congr 2
    exact Finset.sum_congr rfl fun r _ ↦ Real.mul_rpow (by positivity) (projNorm_nonneg ..)
  refine (dpair_cellAvg_mono hfin hone).trans ?_
  -- the average
  set c : ℕ → ℝ := fun r ↦ (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p with hc
  have hc0 (r) : 0 ≤ c r := Real.rpow_nonneg (by positivity) _
  set M : ℝ := ((lowCellsOf n v z).ncard : ℝ) with hM
  have hM0 : 0 < M := Nat.cast_pos.2 (lowCellsOf_ncard_pos (by omega) z)
  have havg (r) (hr : r ∈ Finset.range N) : (∑ i ∈ hfin.toFinset, projNorm (latticePt n i) (n + 2) u.grad (r + 2) ^ p) / M ≤ 3 ^ d * X r := by
    rw [← cellAvg_eq_sum hfin fun i ↦ projNorm (latticePt n i) (n + 2) u.grad (r + 2) ^ p]
    exact cellAvg_projNorm_rpow_le hnv z u.grad r hp (hX r (Finset.mem_range.1 hr))
  have e := cellAvg_eq_sum hfin fun i ↦ A * ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, c r * projNorm (latticePt n i) (n + 2) u.grad (r + 2) ^ p + t ^ p)
  refine (le_of_eq e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, ← hM,
    mul_div_assoc, add_div, mul_div_cancel_left₀ _ hM0.ne', Finset.sum_div]
  have h5 : ∑ r ∈ Finset.range N, (∑ i ∈ hfin.toFinset, c r * projNorm (latticePt n i) (n + 2) u.grad (r + 2) ^ p) / M ≤
      3 ^ d * ∑ r ∈ Finset.range N, c r * X r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (havg r hr) (hc0 r)).trans_eq (by ring)
  have h6 : t ^ p = 24 ^ p * ((5 / 6 : ℝ) ^ N * T) ^ p := by rw [htd, Real.mul_rpow (by norm_num) (by positivity)]
  have hS0 : 0 ≤ ∑ r ∈ Finset.range N, c r * X r := by
    refine Finset.sum_nonneg fun r hr ↦ mul_nonneg (hc0 r) (le_trans (dpair_cellAvg_nonneg (lowCellsOf_finite (by omega) z)
      fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (hX r (Finset.mem_range.1 hr) z (by rw [sub_self, norm_zero]; exact h3v.le)))
  have hT0 : 0 ≤ ((5 / 6 : ℝ) ^ N * T) ^ p := Real.rpow_nonneg (by positivity) _
  have h24 : (0 : ℝ) < 24 ^ p := by positivity
  calc A * ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, (∑ i ∈ hfin.toFinset, c r * projNorm (latticePt n i) (n + 2) u.grad (r + 2) ^ p) / M + t ^ p)
      ≤ A * ((N : ℝ) + 1) ^ p * ((3 ^ d + 24 ^ p) * (∑ r ∈ Finset.range N, c r * X r + ((5 / 6 : ℝ) ^ N * T) ^ p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [h6]
        nlinarith [mul_nonneg h24.le hS0, mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) hT0]
    _ = A * (3 ^ d + 24 ^ p) * ((N : ℝ) + 1) ^ p * (∑ r ∈ Finset.range N, c r * X r + ((5 / 6 : ℝ) ^ N * T) ^ p) := by ring
    _ ≤ _ := by gcongr; linarith

end ScalarMultifractal.Levels.OneParent
