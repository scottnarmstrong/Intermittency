module

public import ScalarMultifractal.One.Diff.Moments.Grid
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Oscillation.Sum.Holder
import IntermittentField.Exponents.Oscillation.Sum.Mono

/-! # The means over the depths as sums over lattice cells (Section 14.2, Step 2e)

Source: `sections/14b-one.tex:310-317`. The cubes of depth `j ≤ 1` of `W_I` are not lattice cells; Jensen's
inequality passes to the depth `j + 2`. Then `(∑_{j ≤ T} 3^{-j} ‖P_j F‖²)^{3/2}` is at most twice
`∑_{j ≤ T} 3^{-j}` times the mean of `|(F)_{Q'}|³` over the cells of depth `j + 2`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

private theorem card_cellIndex {n k : ℤ} (h : n ≤ k) :
    (finite_cellIndex d n k).toFinset.card = 3 ^ (d * (k - n).toNat) := by
  rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), TwoLevel.ncard_cellIndex_eq_pow h]

private theorem nonempty_cellIndex {n k : ℤ} (h : n ≤ k) : (finite_cellIndex d n k).toFinset.Nonempty := by
  rw [← Finset.card_pos, card_cellIndex h]
  positivity

/-- The mean over a cube is the mean over its cells. -/
private theorem volumeAverageVec_eq_mean {n k : ℤ} (h : n ≤ k) (c : Vec d) {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun x ↦ F x j) (cube c k)) :
    volumeAverageVec (cube c k) F = (((finite_cellIndex d n k).toFinset.card : ℕ) : ℝ)⁻¹ •
      ∑ y ∈ (finite_cellIndex d n k).toFinset, volumeAverageVec (cube (c + latticePt n y) n) F := by
  have := (finite_cellIndex d n k).fintype
  funext j
  refine (volumeAverage_cube_eq_cellAvg h c (hF j)).trans ?_
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv, cellAvg,
    finsum_eq_sum_of_fintype, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), Nat.card_coe_set_eq]
  congr 1
  exact (Finset.sum_subtype (finite_cellIndex d n k).toFinset (fun _ ↦ Set.Finite.mem_toFinset _)
    fun y ↦ volumeAverageVec (cube (c + latticePt n y) n) F j).symm

/-- Jensen's inequality from a cube to its cells. -/
private theorem rpow_average_le_gridSum {n k : ℤ} (h : n ≤ k) (c : Vec d) {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun x ↦ F x j) (cube c k)) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (vecNorm (volumeAverageVec (cube c k) F)) ^ p ≤
      gridSum c k n (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ p) /
        3 ^ (d * (k - n).toNat) := by
  have hp0 : 0 ≤ p := by linarith
  have h1 := IntermittentField.exosc_norm_rpow_avg_le (finite_cellIndex d n k).toFinset
    (fun y ↦ volumeAverageVec (cube (c + latticePt n y) n) F) hp (nonempty_cellIndex h)
  rw [← volumeAverageVec_eq_mean h c hF] at h1
  rw [ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
    fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _, ENNReal.div_eq_inv_mul, gridSum, card_cellIndex h,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 2
  · rw [Nat.cast_pow, ENNReal.ofReal_pow (by positivity)]
    norm_num
  · exact funext fun y ↦ (ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0).symm

/-- The mean of `|(F)_Q|^p` over the cells of a cube increases with the depth. -/
private theorem gridMean_mono {n j k : ℤ} (hn : n ≤ j) (hj : j ≤ k) (c : Vec d) {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun x ↦ F x j) (cube c k)) {p : ℝ} (hp : 1 ≤ p) :
    gridSum c k j (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ p) /
        3 ^ (d * (k - j).toNat) ≤
      gridSum c k n (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ p) /
        3 ^ (d * (k - n).toNat) := by
  rw [gridSum_nested c hj hn]
  have h1 : gridSum c k j (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ p) ≤
      (∑ y ∈ (finite_cellIndex d j k).toFinset, gridSum (c + latticePt j y) j n
        (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ p)) / 3 ^ (d * (j - n).toNat) := by
    rw [gridSum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [← ENNReal.div_eq_inv_mul]
    exact rpow_average_le_gridSum hn _ (fun i ↦ (hF i).mono_set
      ((cube_cellPartition hj c).2.1 y ((Set.Finite.mem_toFinset _).1 hy))) hp
  refine (ENNReal.div_le_div_right h1 _).trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ← ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), ← pow_add, ← mul_add]
  congr 4
  omega

/-- The mean of the squares at a depth, to the power `3/2`. -/
private theorem depthEnergy_rpow_le (x : Vec d) (i : ℤ) (F : Vec d → Vec d) (n : ℕ) :
    depthEnergy x i F n ^ (3 / 2 : ℝ) ≤
      gridSum x i (i - n) (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ (3 : ℝ)) /
        3 ^ (d * (i - (i - n : ℤ)).toNat) := by
  have hle : i - (n : ℤ) ≤ i := by omega
  set T := (finite_cellIndex d (i - n) i).toFinset with hT
  have hc : (T.card : ℝ≥0∞) = 3 ^ (d * (i - (i - n : ℤ)).toNat) := by
    rw [hT, card_cellIndex hle]
    norm_num
  have hc0 : (T.card : ℝ≥0∞) ≠ 0 := by rw [hc]; positivity
  have hct : (T.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have e : depthEnergy x i F n = ∑ y ∈ T, (T.card : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (vecNorm (volumeAverageVec (cube (x + latticePt (i - n) y) (i - n)) F)) ^ (2 : ℝ) := by
    rw [← Finset.mul_sum, ← ENNReal.div_eq_inv_mul, depthEnergy,
      finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex d (i - n) i),
      Set.ncard_eq_toFinset_card _ (finite_cellIndex d (i - n) i)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [compare_rotCube_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (vecNorm_nonneg _),
      vecNorm_sq_eq_vecNormSq]
    rfl
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow T (fun _ ↦ (T.card : ℝ≥0∞)⁻¹)
    (fun y ↦ ENNReal.ofReal (vecNorm (volumeAverageVec (cube (x + latticePt (i - n) y) (i - n)) F)) ^
      (2 : ℝ)) (by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc0 hct])
    (p := 3 / 2) (by norm_num)
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← ENNReal.div_eq_inv_mul, hc, gridSum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **The depths `n ≤ T` to the power `3/2`**, by the means of `|(F)_Q|³` over the cells of depth `n + 2`. -/
theorem rpow_sum_depthEnergy_le (x : Vec d) (i : ℤ) {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun y ↦ F y j) (cube x i)) (T : ℕ) :
    (∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) * depthEnergy x i F n) ^
        (3 / 2 : ℝ) ≤
      2 * ∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) *
        (gridSum x i (i - 2 - n) (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q F)) ^ (3 : ℝ)) /
          3 ^ (d * (n + 2))) := by
  have hw : ∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) ≤ 2 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    have e (n : ℕ) : (3 : ℝ) ^ (-(n : ℝ)) = (1 / 3 : ℝ) ^ n := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    simp only [e]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
      fun _ _ ↦ by positivity).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h1 := IntermittentField.exosc_tsum_rpow_le (p := 3 / 2) (by norm_num)
    (fun n ↦ if n ∈ Finset.range (T + 1) then ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) else 0)
    (depthEnergy x i F) (τ := 2) (by rwa [tsum_eq_sum (s := Finset.range (T + 1)) (fun n hn ↦ ite_eq_right hn),
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn])
  rw [tsum_eq_sum (s := Finset.range (T + 1)) (fun n hn ↦ by rw [ite_eq_right hn, zero_mul]),
    tsum_eq_sum (s := Finset.range (T + 1)) (fun n hn ↦ by rw [ite_eq_right hn, zero_mul]),
    Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left hn]] at h1
  refine h1.trans (mul_le_mul' ?_ ?_)
  · calc (2 : ℝ≥0∞) ^ (3 / 2 - 1 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := ENNReal.rpow_one _
  · refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [ite_eq_left hn]
    refine mul_le_mul' le_rfl ((depthEnergy_rpow_le x i F n).trans ?_)
    refine (gridMean_mono (n := i - 2 - n) (by omega) (by omega) x hF (by norm_num)).trans (le_of_eq ?_)
    congr 3
    omega

end ScalarMultifractal.One.Diff.Moments
