module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Levels.LOne.Projections
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Inviscid.Cells.Bound
import QuenchedIntermittency.Common.Rates.PowerMean
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import ScalarMultifractal.Increments.Viscous.Translate
import ScalarMultifractal.WeightedRecursion.Averages

/-!
# Moments of the cell averages of a field

Source: `sections/07-levels.tex:109` (proof of Proposition 7.5, Step 3: "Jensen's inequality, the multiplicity `9^d`
of the cubes `9G`"). For the cells `G` of scale `n` in a cell `U` of scale `v`, the moment of order `p` over `G` of
the `L¹` norms of the averages of a field on the cells of scale `n - r` in `9G` is at most `3^d` times the largest
moment of order `p` of these averages in `U` and its neighbours.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open ScalarMultifractal.Levels.LOne

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The average over a finite set as a sum. -/
theorem cellAvg_eq_sum {s : Set (Fin d → ℤ)} (hs : s.Finite) (F : (Fin d → ℤ) → ℝ) :
    (cellAvg s fun y ↦ F y) = (∑ i ∈ hs.toFinset, F i) / s.ncard := by
  rw [cellAvg, finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ hs, Nat.card_coe_set_eq]

/-- The average over the subcells of a cell in terms of the displacements from its centre. -/
theorem cellAvg_lowCellsOf {n s : ℤ} (hns : n ≤ s) (u : Fin d → ℤ) (F : Vec d → ℝ) :
    (cellAvg (lowCellsOf n s u) fun i ↦ F (latticePt n i)) = cellAvg (cellIndex d n s) fun y ↦ F (latticePt s u + latticePt n y) := by
  rw [Viscous.cellAvg_lowCellsOf hns u fun i ↦ F (latticePt n i)]
  simp only [latticePt_add, latticePt_dcScale hns, add_comm (latticePt n _)]

/-- The mean of a field is at most the mean of the norms of its averages over the cells. -/
private theorem projNorm_zero_le {c : Vec d} {k : ℤ} {g : Vec d → Vec d} (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k))
    (m : ℕ) : projNorm c k g 0 ≤ projNorm c k g m := by
  rw [projNorm_zero]
  have hs := finite_cellIndex d (k - m) k
  have hN : (0 : ℝ) ≤ ((cellIndex d (k - m) k).ncard : ℝ) := Nat.cast_nonneg _
  have e : volumeAverageVec (cube c k) g = ((cellIndex d (k - m) k).ncard : ℝ)⁻¹ • ∑ y ∈ hs.toFinset,
      volumeAverageVec (cube (c + latticePt (k - m) y) (k - m)) g := by
    ext a
    have h1 := (volumeAverage_eq_cellAvg (by omega : k - (m : ℤ) ≤ k) c (hg a)).trans
      (cellAvg_eq_sum hs fun y ↦ volumeAverage (cube (c + latticePt (k - m) y) (k - m)) fun p ↦ g p a)
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact h1
  have h2 := cellAvg_eq_sum hs fun y ↦ vecNorm (volumeAverageVec (cube (c + latticePt (k - m) y) (k - m)) g)
  rw [projNorm, h2, e, TwoLevel.chain_vecNorm_smul, abs_of_nonneg (inv_nonneg.2 hN), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (TwoLevel.chain_vecNorm_sum_le _ _) hN

/-- The first projections are controlled by the third. -/
theorem projNorm_le_two {c : Vec d} {k : ℤ} {g : Vec d → Vec d} (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k)) {j : ℕ}
    (hj : j ≤ 2) : projNorm c k g j ≤ projNorm c k g 2 := by
  have h1 := cellAvg_projNorm c k g j 0
  have h2 := cellAvg_projNorm c k g j (2 - j)
  rw [zero_add] at h1
  rw [Nat.sub_add_cancel hj] at h2
  rw [← h1, ← h2]
  exact dpair_cellAvg_mono (finite_cellIndex d _ _) fun y ↦
    projNorm_zero_le (fun a ↦ (hg a).mono_set (cell_subset (by omega) c y.2)) _

/-- **Shifted cells.** The mean of `F(i + a)` over the cells `i` of a cell `U` is at most `3^d` times the largest mean of `F` over `U` and
its neighbours. -/
private theorem cellAvg_shift_le {n v : ℤ} (hnv : n ≤ v) (z a : Fin d → ℤ) (ha : ‖latticePt n a‖ ≤ (3 : ℝ) ^ v) {F : (Fin d → ℤ) → ℝ}
    (hF : ∀ i, 0 ≤ F i) {X : ℝ} (hX : ∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v →
      (cellAvg (lowCellsOf n v z') fun i ↦ F i) ≤ X) : (cellAvg (lowCellsOf n v z) fun i ↦ F (i + a)) ≤ 3 ^ d * X := by
  classical
  have h3 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  let I (z' : Fin d → ℤ) : Finset (Fin d → ℤ) := (lowCellsOf_finite hnv z').toFinset
  have hI (z' i) : i ∈ I z' ↔ latticePt n i ∈ cube (latticePt v z') v := by
    rw [Set.Finite.mem_toFinset]
    rfl
  let K : Finset (Fin d → ℤ) := (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 1).image (z + ·)
  have hKcard : (K.card : ℝ) ≤ 3 ^ d := by
    have h1 : K.card ≤ 3 ^ d := Finset.card_image_le.trans (by simp [Fintype.card_piFinset])
    exact_mod_cast h1
  have hKn (z') (hz' : z' ∈ K) : ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz'
    rw [latticePt_add, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg h3.le).2 fun k ↦ ?_
    have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 he k)
    have h2 : |(e k : ℝ)| ≤ 1 := by exact_mod_cast abs_le.2 h1
    rw [latticePt, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3]
    exact mul_le_of_le_one_right h3.le h2
  set N : ℝ := ((cellIndex d n v).ncard : ℝ) with hN
  have hN0 : 0 < N := by
    have := lowCellsOf_ncard_pos hnv z
    rw [lowCellsOf_ncard hnv] at this
    exact Nat.cast_pos.2 this
  have havg (z') (f : (Fin d → ℤ) → ℝ) : (cellAvg (lowCellsOf n v z') fun i ↦ f i) = (∑ i ∈ I z', f i) / N := by
    rw [cellAvg_eq_sum (lowCellsOf_finite hnv z') f, lowCellsOf_ncard hnv]
  have hsum (z') (hz' : z' ∈ K) : ∑ i ∈ I z', F i ≤ X * N := by
    have := hX z' (hKn z' hz')
    rwa [havg, div_le_iff₀ hN0] at this
  have hsub : (I z).image (· + a) ⊆ K.biUnion I := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have h1 := mem_cube_iff_norm_sub_lt.1 ((hI z i).1 hi)
    have h2 := qilowB_lattice_mem_ancestor hnv (i + a)
    have h4 := mem_cube_iff_norm_sub_lt.1 h2
    refine Finset.mem_biUnion.2 ⟨_, Finset.mem_image.2 ⟨cellOf v (latticePt n (i + a)) - z, Fintype.mem_piFinset.2 fun k ↦ ?_, add_sub_cancel _ _⟩,
      (hI _ _).2 h2⟩
    have h5 : ‖latticePt v (cellOf v (latticePt n (i + a)) - z)‖ < 2 * (3 : ℝ) ^ v := by
      have e : latticePt v (cellOf v (latticePt n (i + a)) - z) =
          -(latticePt n (i + a) - latticePt v (cellOf v (latticePt n (i + a)))) + ((latticePt n i - latticePt v z) + latticePt n a) := by
        have e1 : latticePt v (cellOf v (latticePt n (i + a)) - z) = latticePt v (cellOf v (latticePt n (i + a))) - latticePt v z := by
          rw [eq_sub_iff_add_eq, ← latticePt_add, sub_add_cancel]
        rw [e1, latticePt_add n i a]
        abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_neg]
      have := norm_add_le (latticePt n i - latticePt v z) (latticePt n a)
      linarith
    have h6 := (norm_le_pi_norm (latticePt v (cellOf v (latticePt n (i + a)) - z)) k).trans_lt h5
    rw [latticePt, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3, mul_comm,
      mul_lt_mul_iff_left₀ h3] at h6
    have h7 : |(cellOf v (latticePt n (i + a)) - z) k| < 2 := by exact_mod_cast h6
    exact Finset.mem_Icc.2 ⟨by have := (abs_lt.1 h7).1; omega, by have := (abs_lt.1 h7).2; omega⟩
  rw [havg z fun i ↦ F (i + a), div_le_iff₀ hN0]
  calc ∑ i ∈ I z, F (i + a) = ∑ j ∈ (I z).image (· + a), F j := (Finset.sum_image (add_left_injective a).injOn).symm
    _ ≤ ∑ j ∈ K.biUnion I, F j := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hF j
    _ = ∑ z' ∈ K, ∑ j ∈ I z', F j := by
        refine Finset.sum_biUnion fun x _ y _ hxy ↦ Finset.disjoint_left.2 fun i hi hi' ↦ ?_
        exact Set.disjoint_left.1 (lowCellsOf_disjoint n v hxy) ((hI x i).1 hi) ((hI y i).1 hi')
    _ ≤ ∑ _z' ∈ K, X * N := Finset.sum_le_sum hsum
    _ ≤ 3 ^ d * X * N := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have hXN : 0 ≤ X * N := (Finset.sum_nonneg fun i _ ↦ hF i).trans (hsum z (Finset.mem_image.2 ⟨0, by simp [Fintype.mem_piFinset], add_zero z⟩))
        exact mul_le_mul_of_nonneg_right hKcard hXN

/-- **The moments of the projections in the enlarged cells.** -/
theorem cellAvg_projNorm_rpow_le {n v : ℤ} (hnv : n + 2 ≤ v) (z : Fin d → ℤ) (g : Vec d → Vec d) (r : ℕ) {p : ℝ} (hp : 1 ≤ p) {X : ℝ}
    (hX : ∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v →
      (cellAvg (lowCellsOf (n - r) v z') fun i ↦ vecNorm (volumeAverageVec (cube (latticePt (n - r) i) (n - r)) g) ^ p) ≤ X) :
    (cellAvg (lowCellsOf n v z) fun i ↦ projNorm (latticePt n i) (n + 2) g (r + 2) ^ p) ≤ 3 ^ d * X := by
  have hp0 : 0 < p := by linarith
  have hnv' : n ≤ v := by omega
  -- Jensen in one cell
  have hJ (s : Set (Fin d → ℤ)) (f : s → ℝ) (hf : ∀ y, 0 ≤ f y) : cellAvg s f ^ p ≤ cellAvg s fun y ↦ f y ^ p := by
    simpa only [Real.rpow_one, div_one] using Common.qicommon_cellAvg_rpow_le s f hf one_pos hp
  have h1 (z' : Fin d → ℤ) (hz' : ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v) :
      (cellAvg (lowCellsOf n v z') fun i ↦ projNorm (latticePt n i) n g r ^ p) ≤ X := by
    refine le_trans ?_ (hX z' hz')
    rw [cellAvg_lowCellsOf (by omega : n - (r : ℤ) ≤ v) z' fun x ↦ vecNorm (volumeAverageVec (cube x (n - r)) g) ^ p,
      cellAvg_lowCellsOf hnv' z' fun x ↦ projNorm x n g r ^ p,
      WeightedRecursion.cellAvg_nested (by omega : n - (r : ℤ) ≤ n) hnv' (fun x ↦ vecNorm (volumeAverageVec (cube x (n - r)) g) ^ p)]
    exact dpair_cellAvg_mono (finite_cellIndex d _ _) fun y ↦ hJ _ _ fun _ ↦ vecNorm_nonneg _
  have hfin := finite_cellIndex d n (n + 2)
  have hfz := lowCellsOf_finite hnv' z
  set F : (Fin d → ℤ) → ℝ := fun i ↦ projNorm (latticePt n i) n g r ^ p with hF
  have hX0 : 0 ≤ X := le_trans (dpair_cellAvg_nonneg (lowCellsOf_finite (by omega) z) fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (hX z (by rw [sub_self, norm_zero]; positivity))
  have h2 (i : Fin d → ℤ) : projNorm (latticePt n i) (n + 2) g (r + 2) ^ p ≤ cellAvg (cellIndex d n (n + 2)) fun a ↦ F (i + a) := by
    have h := cellAvg_projNorm (latticePt n i) (n + 2) g 2 r
    rw [show n + 2 - ((2 : ℕ) : ℤ) = n by push_cast; ring] at h
    rw [← h]
    refine (hJ _ _ fun _ ↦ projNorm_nonneg ..).trans (le_of_eq ?_)
    simp only [hF, latticePt_add]
  have h4 : (cellAvg (lowCellsOf n v z) fun i ↦ projNorm (latticePt n i) (n + 2) g (r + 2) ^ p) ≤
      cellAvg (lowCellsOf n v z) fun i ↦ cellAvg (cellIndex d n (n + 2)) fun a ↦ F (i + a) := dpair_cellAvg_mono hfz fun i ↦ h2 i
  refine h4.trans ?_
  have h5 : (cellAvg (lowCellsOf n v z) fun i ↦ cellAvg (cellIndex d n (n + 2)) fun a ↦ F (i + a)) =
      cellAvg (cellIndex d n (n + 2)) fun a ↦ cellAvg (lowCellsOf n v z) fun i ↦ F (i + a) := by
    rw [cellAvg_eq_sum hfz fun i ↦ cellAvg (cellIndex d n (n + 2)) fun a ↦ F (i + a),
      cellAvg_eq_sum hfin fun a ↦ cellAvg (lowCellsOf n v z) fun i ↦ F (i + a)]
    have e1 (i : Fin d → ℤ) := cellAvg_eq_sum hfin fun a ↦ F (i + a)
    have e2 (a : Fin d → ℤ) := cellAvg_eq_sum hfz fun i ↦ F (i + a)
    simp only [e1, e2]
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
    ring
  rw [h5]
  refine ivcells_cellAvg_le (by positivity) fun a ↦ ?_
  refine cellAvg_shift_le hnv' z a.1 ?_ (fun i ↦ Real.rpow_nonneg (projNorm_nonneg ..) _) h1
  have h6 := mem_cube_iff_norm_sub_lt.1 (IntermittentField.mem_cellIndex_iff_cube.1 a.2)
  rw [sub_zero] at h6
  have h7 : (3 : ℝ) ^ (n + 2) ≤ (3 : ℝ) ^ v := zpow_le_zpow_right₀ (by norm_num) hnv
  linarith [zpow_pos (three_pos : (0 : ℝ) < 3) v]

end ScalarMultifractal.Levels.OneParent
