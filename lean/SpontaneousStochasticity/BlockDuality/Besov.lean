module

public import Homogenization.Book.Ch03.ABK26.NegativeBesov
public import Homogenization.Besov.Negative
import Homogenization.Besov.Duality.ProjectionLimit

/-! # The squared triadic average identity for the block load -/

public section

namespace SpontaneousStochasticity.BlockDuality

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped BigOperators ENNReal

/-- The order of the negative Besov seminorm in the block estimate. -/
@[expose] noncomputable def blockQuarterOrder : FractionalOrder :=
  ⟨1 / 4, by constructor <;> norm_num⟩

/-- Mean square of the Euclidean norms of the tile averages at depth `j`. -/
@[expose] noncomputable def blockTileMeanSq {d : ℕ} (Q : Homogenization.TriadicCube d)
    (w : Vec d → Vec d) (j : ℕ) : ℝ :=
  descendantsAverage Q j (fun R => ‖HilbertVec.ofVec (cubeAverageVec R w)‖ ^ 2)

/-- The square-root of the running-scale sum in ABK (C.4), with Euclidean tile norms. -/
@[expose] noncomputable def blockNegativeBesov {d : ℕ} (Q : Homogenization.TriadicCube d)
    (w : Vec d → Vec d) : ℝ :=
  Real.sqrt (∑' j : ℕ, (3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2) * blockTileMeanSq Q w j)

theorem blockTileMeanSq_nonneg {d : ℕ} (Q : Homogenization.TriadicCube d)
    (w : Vec d → Vec d) (j : ℕ) : 0 ≤ blockTileMeanSq Q w j :=
  descendantsAverage_nonneg Q j _ (fun _ _ => sq_nonneg _)

private theorem blockTileMeanSq_eq_sum {d : ℕ} (Q : Homogenization.TriadicCube d)
    (w : Vec d → Vec d) (j : ℕ) :
    blockTileMeanSq Q w j =
      ∑ i : Fin d, cubeBesovCircDepthAverage Q 2 (fun x => w x i) j := by
  simp only [blockTileMeanSq, HilbertVec.norm_sq_eq_sum_sq, cubeBesovCircDepthAverage,
    descendantsAverage, ENNReal.toReal_ofNat, Real.norm_eq_abs,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Real.rpow_two, sq_abs, cubeAverageVec]

theorem blockTileMeanSq_summable {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    Summable (fun j : ℕ => (3 : ℝ) ^ (-(j : ℝ) / 2) * blockTileMeanSq Q F.toField j) := by
  let M := ∑ i : Fin d, (cubeLpNorm Q 2 (fun x => F.toField x i)) ^ 2
  have hM (j : ℕ) : blockTileMeanSq Q F.toField j ≤ M := by
    rw [blockTileMeanSq_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : MemLp (fun x => F.toField x i) 2 (normalizedCubeMeasure Q) :=
      ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
        (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap).comp_memLp'
          F.euclideanMemLp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      cubeBesovCircDepthAverage_le_cubeLpNorm_rpow Q 2 (fun x => F.toField x i) j
        (by norm_num) (by norm_num) hi
  have hweight (j : ℕ) : (3 : ℝ) ^ (-(j : ℝ) / 2) = ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  simp_rw [hweight]
  exact ((summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_right M).of_nonneg_of_le
      (fun j => mul_nonneg (by positivity) (blockTileMeanSq_nonneg Q F.toField j))
      (fun j => mul_le_mul_of_nonneg_left (hM j) (by positivity))

/-- The normalized square identity at line 175, indexed by depth
`j = n - ℓ` for `ℓ ≤ n`. -/
theorem blockNegativeBesov_sq_eq_tsum {d : ℕ} (Q : Homogenization.TriadicCube d)
    (w : Vec d → Vec d) :
    (3 : ℝ) ^ (-(Q.scale : ℝ) / 2) * blockNegativeBesov Q w ^ 2 =
      ∑' j : ℕ, (3 : ℝ) ^ (-(j : ℝ) / 2) * blockTileMeanSq Q w j := by
  rw [blockNegativeBesov, Real.sq_sqrt (tsum_nonneg (fun j =>
    mul_nonneg (by positivity) (blockTileMeanSq_nonneg Q w j))), ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 2
  ring

/-- A single depth is bounded by the normalized seminorm with its exact reciprocal weight. -/
theorem blockTileRMS_le_negativeBesov {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) (j : ℕ) :
    Real.sqrt (blockTileMeanSq Q F.toField j) ≤
      (3 : ℝ) ^ ((j : ℝ) / 4) *
        ((3 : ℝ) ^ (-(Q.scale : ℝ) / 4) * blockNegativeBesov Q F.toField) := by
  let S := (3 : ℝ) ^ (-(Q.scale : ℝ) / 4) * blockNegativeBesov Q F.toField
  have hn : ∀ i : ℕ, 0 ≤ (3 : ℝ) ^ (-(i : ℝ) / 2) * blockTileMeanSq Q F.toField i :=
    fun i => mul_nonneg (by positivity) (blockTileMeanSq_nonneg Q F.toField i)
  have h := (blockTileMeanSq_summable Q F).le_tsum j (fun i _ => hn i)
  rw [← blockNegativeBesov_sq_eq_tsum] at h
  have hpow (a : ℝ) : ((3 : ℝ) ^ (a / 4)) ^ (2 : ℕ) = (3 : ℝ) ^ (a / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hs : S ^ 2 = (3 : ℝ) ^ (-(Q.scale : ℝ) / 2) * blockNegativeBesov Q F.toField ^ 2 := by
    dsimp [S]
    rw [mul_pow, hpow]
  change Real.sqrt _ ≤ (3 : ℝ) ^ ((j : ℝ) / 4) * S
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
      (-(j : ℝ) / 2))).mp
    rw [mul_pow, hpow, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have hz : -(j : ℝ) / 2 + (j : ℝ) / 2 = 0 := by ring
    rw [hz, Real.rpow_zero, one_mul, hs]
    exact h

private theorem blockRunningSummable {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    Summable fun j : ℕ =>
      (3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2) * blockTileMeanSq Q F.toField j := by
  convert (blockTileMeanSq_summable Q F).mul_left ((3 : ℝ) ^ ((Q.scale : ℝ) / 2)) using 1
  funext j
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 2
  ring

private theorem blockDepthComparison {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) (j : ℕ) :
    let E := cubeEuclideanNegativeBesovDepthEnergy Q blockQuarterOrder FiniteLpExponent.two F j
    let B := ENNReal.ofReal
      ((3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2) * blockTileMeanSq Q F.toField j)
    E ≤ B ∧ B ≤ (d : ℝ≥0∞) ^ 2 * E := by
  classical
  dsimp only
  have hp : FiniteLpExponent.two.exponent.toReal = 2 := by norm_num [FiniteLpExponent.two]
  have hscale : Q.scale - (j : ℤ) ≤ Q.scale := by omega
  have hset : descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q hscale]
    congr 1
    omega
  let D := descendantsAtDepth Q j
  have hcard : 0 < (D.card : ℝ) := by
    exact_mod_cast (descendantsAtDepth_nonempty Q j).card_pos
  have hweight : blockQuarterOrder.1 * (2 : ℝ) * ((Q.scale - (j : ℤ) : ℤ) : ℝ) =
      ((Q.scale : ℝ) - j) / 2 := by
    simp only [blockQuarterOrder, Int.cast_sub, Int.cast_natCast]
    ring
  unfold cubeEuclideanNegativeBesovDepthEnergy blockTileMeanSq descendantsAverage
  rw [hp, hweight, hset]
  rw [show (∑ R ∈ (descendantsAtDepth Q j).attach,
      (ENNReal.ofReal ‖cubeAverageVec R.1 F.toField‖) ^ (2 : ℝ)) =
      ∑ R ∈ descendantsAtDepth Q j, (ENNReal.ofReal ‖cubeAverageVec R F.toField‖) ^ (2 : ℝ)
    from Finset.sum_attach _ (fun R => (ENNReal.ofReal ‖cubeAverageVec R F.toField‖) ^ (2 : ℝ))]
  simp only [ENNReal.rpow_two]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (inv_nonneg.mpr hcard.le),
    ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2)))]
  let A := ENNReal.ofReal ((3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2)) * (D.card : ℝ≥0∞)⁻¹
  let S := ∑ R ∈ D, (ENNReal.ofReal ‖cubeAverageVec R F.toField‖) ^ 2
  let T := ∑ R ∈ D, ENNReal.ofReal (‖HilbertVec.ofVec (cubeAverageVec R F.toField)‖ ^ 2)
  change A * S ≤ A * T ∧ A * T ≤ (d : ℝ≥0∞) ^ 2 * (A * S)
  constructor
  · apply mul_le_mul_of_nonneg_left _ bot_le
    apply Finset.sum_le_sum
    intro R _
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    gcongr
    exact HilbertVec.norm_le_norm_ofVec _
  · rw [mul_left_comm ((d : ℝ≥0∞) ^ 2)]
    apply mul_le_mul_of_nonneg_left _ bot_le
    dsimp only [T, S]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro R _
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow, ← ENNReal.ofReal_natCast d,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    gcongr
    exact HilbertVec.norm_ofVec_le_mul_norm _

/-- Comparison with the existing CoarseGraining seminorm, whose tile norm is the
coordinate supremum norm. The Euclidean convention is the one in (C.4). -/
theorem blockNegativeBesov_compare {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    let A := cubeEuclideanNegativeBesovESeminorm Q blockQuarterOrder FiniteLpExponent.two F
    A ≤ ENNReal.ofReal (blockNegativeBesov Q F.toField) ∧
      ENNReal.ofReal (blockNegativeBesov Q F.toField) ≤ (d : ℝ≥0∞) * A := by
  dsimp only
  have hp : FiniteLpExponent.two.exponent.toReal⁻¹ = (1 / 2 : ℝ) := by
    norm_num [FiniteLpExponent.two]
  have hnonneg : ∀ j : ℕ, 0 ≤ (3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2) *
      blockTileMeanSq Q F.toField j := fun j =>
    mul_nonneg (by positivity) (blockTileMeanSq_nonneg Q F.toField j)
  rw [cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy, hp,
    blockNegativeBesov, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hnonneg) (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ENNReal.ofReal_tsum_of_nonneg hnonneg (blockRunningSummable Q F)]
  constructor
  · exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j =>
      (blockDepthComparison Q F j).1) (by norm_num)
  · have hs : (∑' j : ℕ, ENNReal.ofReal
        ((3 : ℝ) ^ (((Q.scale : ℝ) - j) / 2) * blockTileMeanSq Q F.toField j)) ≤
        (d : ℝ≥0∞) ^ 2 * ∑' j, cubeEuclideanNegativeBesovDepthEnergy Q blockQuarterOrder
          FiniteLpExponent.two F j := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun j => (blockDepthComparison Q F j).2
    refine (ENNReal.rpow_le_rpow hs (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    norm_num

end SpontaneousStochasticity.BlockDuality
