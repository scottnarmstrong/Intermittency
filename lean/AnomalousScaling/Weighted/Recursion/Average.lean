module

public import AnomalousScaling.Weighted.Defs.Observables
import Mathlib.Analysis.MeanInequalities

/-!
# Averaging over the children

The tiling and normalized counting-measure Minkowski step in AZ
Lemma l.wt.recursion (08:331).
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

private theorem recursion_minkowski {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpinv : 0 < 1 / p := one_div_pos.2 hp0
  by_cases hf : ∀ i ∈ s, f i ≠ ∞
  swap
  · push Not at hf
    obtain ⟨i, hi, hfi⟩ := hf
    have H := Finset.single_le_sum (f := fun i ↦ f i ^ p) (fun _ _ ↦ zero_le) hi
    rw [hfi, ENNReal.top_rpow_of_pos hp0, top_le_iff] at H
    rw [H, ENNReal.top_rpow_of_pos hpinv, top_add]
    exact le_top
  by_cases hg : ∀ i ∈ s, g i ≠ ∞
  swap
  · push Not at hg
    obtain ⟨i, hi, hgi⟩ := hg
    have H := Finset.single_le_sum (f := fun i ↦ g i ^ p) (fun _ _ ↦ zero_le) hi
    rw [hgi, ENNReal.top_rpow_of_pos hp0, top_le_iff] at H
    rw [H, ENNReal.top_rpow_of_pos hpinv, add_top]
    exact le_top
  have hsum (F : ι → ℝ≥0∞) (hF : ∀ i ∈ s, F i ≠ ∞) :
      (∑ i ∈ s, F i ^ p) ^ (1 / p) =
        ENNReal.ofReal ((∑ i ∈ s, (F i).toReal ^ p) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hpinv.le,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hF i hi)]
  rw [hsum f hf, hsum g hg, hsum (fun i ↦ f i + g i) (fun i hi ↦ ENNReal.add_ne_top.2
    ⟨hf i hi, hg i hi⟩), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.Lp_add_le_of_nonneg (s := s) (f := fun i ↦ (f i).toReal)
    (g := fun i ↦ (g i).toReal) hp (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [ENNReal.toReal_add (hf i hi) (hg i hi)]

/-- Apply finite Minkowski to the child bounds for the same gradient field, after tiling
the inner cube. The affine term has a coefficient independent of the child. -/
theorem windowCellMoment_root_le_child_averages {d : ℕ} {n : ℤ} {h : ℕ} {w : Window d}
    (hn : n + 2 ≤ w.scale - h) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) (G : Vec d → Vec d)
    (C : ℝ≥0∞) (A B U : (Fin d → ℤ) → ℝ≥0∞)
    (hchild : ∀ j ∈ cellIndex d 0 h,
      ENNReal.ofReal (windowCellMoment n e' p (childWindow h w j) G) ^ (1 / p) ≤
        C * A j ^ (1 / p) + U j * B j ^ (1 / p)) :
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    ENNReal.ofReal (windowCellMoment n e' p w G) ^ (1 / p) ≤
      C * ((∑ j ∈ s, A j) / (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, U j ^ p * B j) / (s.card : ℝ≥0∞)) ^ (1 / p) := by
  classical
  intro s
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv : 0 < 1 / p := one_div_pos.2 hp0
  have hround : (1 / p) * p = 1 := one_div_mul_cancel hp0.ne'
  have hpC : p * (1 / p) = 1 := by rw [mul_comm, hround]
  have hs : ∀ j, j ∈ s ↔ j ∈ cellIndex d 0 h := fun _ ↦ Set.Finite.mem_toFinset _
  have hcard : s.card = (cellIndex d 0 h).ncard := (Set.ncard_eq_toFinset_card _ (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega))).symm
  let f := fun j ↦ C * A j ^ (1 / p)
  let g := fun j ↦ U j * B j ^ (1 / p)
  rw [windowCellMoment_eq_average_children hn, finsum_mem_eq_finite_toFinset_sum _
    (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)), ← hcard,
    ENNReal.ofReal_div_of_pos]
  swap
  · have hzero : (0 : Fin d → ℤ) ∈ cellIndex d 0 h := by
      simp only [cellIndex, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
      rw [mem_openCubeSet_originCube_iff]
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, mul_zero]
      constructor <;> (have H : (0 : ℝ) < 3 ^ (h : ℤ) := zpow_pos three_pos _; linarith)
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, (hs _).2 hzero⟩)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ windowCellMoment_nonneg ..),
    ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hinv.le]
  have hsum : ∑ j ∈ s, ENNReal.ofReal (windowCellMoment n e' p (childWindow h w j) G) ≤
      ∑ j ∈ s, (f j + g j) ^ p := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have H := ENNReal.rpow_le_rpow (hchild j ((hs j).1 hj)) hp0.le
    rwa [← ENNReal.rpow_mul, hround, ENNReal.rpow_one] at H
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hsum hinv.le) _).trans ?_
  refine (mul_le_mul_left (recursion_minkowski s f g hp) _).trans_eq ?_
  have hF : (∑ j ∈ s, f j ^ p) = C ^ p * ∑ j ∈ s, A j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [f]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hround, ENNReal.rpow_one]
  have hG : (∑ j ∈ s, g j ^ p) = ∑ j ∈ s, U j ^ p * B j :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hround, ENNReal.rpow_one]
  simp only [hF, hG, add_mul, div_eq_mul_inv]
  change (C ^ p * _) ^ (1 / p) * _ + _ = C * (_ * _) ^ (1 / p) + (_ * _) ^ (1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv.le, ENNReal.mul_rpow_of_nonneg _ _ hinv.le,
    ENNReal.mul_rpow_of_nonneg _ _ hinv.le, ← ENNReal.rpow_mul, hpC, ENNReal.rpow_one, mul_assoc]
  simp only [one_mul, one_div]

end AnomalousScaling.Weighted
