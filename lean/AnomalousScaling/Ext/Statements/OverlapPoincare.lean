module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import AnomalousScaling.Ext.Statements.OverlapDescendants
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Ext.Statements.GradientEmbedding
import Homogenization.Besov.Negative
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.H1.Translation
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The multiscale Poincaré inequality on the overlapping cubes

The case `s = 1`, `p = q ≥ 2` of (C.14) of ABK26 on an overlapping cube `z + □_n` of `□_m`: the
oscillation in `L^q` is at most `C(d) q ∑_{k < n} 3^k` times the `ℓ^q` mean of `|(∇u)_{z' + □_k}|`
over the triadic subcubes `z' + □_k` of `z + □_n`. The mean over `z` of the `q`-th powers of these
means is at most `3^d` times the `q`-th power of the mean over all the subcubes of `□_m`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The normalized `ℓ^p` mean of `|(F)_T|` over the triadic subcubes `T` of the overlapping cube of
`S` which are `k` scales below `S`. -/
@[expose] noncomputable def overlapMeansNorm (S : TriadicCube d) (p : ℝ) (F : Vec d → Vec d)
    (k : ℕ) : ℝ :=
  cubeMeansNorm (overlapOrigin S) p (fun x ↦ F (x + triadicCubeShift S)) (k + 1)

theorem overlapMeansNorm_nonneg (S : TriadicCube d) (p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    0 ≤ overlapMeansNorm S p F k :=
  cubeMeansNorm_nonneg _ _ _ _

/-- The mean over the overlapping cubes of depth `j`. -/
theorem centersAverage_overlapMeansNorm_rpow_le (Q : TriadicCube d) (j k : ℕ) {p : ℝ} (hp : 0 < p)
    (F : Vec d → Vec d) :
    ScalarOverlap.centersAverage Q j (fun S ↦ overlapMeansNorm S p F k ^ p) ≤
      3 ^ d * cubeMeansNorm Q p F (j + 1 + k) ^ p := by
  rw [cubeMeansNorm_rpow Q hp]
  refine le_trans (le_of_eq ?_) (centersAverage_descendantsAverage_overlapCell_le Q j k
    (a := fun R ↦ vecNorm (cubeAverageVec R F) ^ p) fun T ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  refine congrArg (ScalarOverlap.centersAverage Q j) (funext fun S ↦ ?_)
  rw [overlapMeansNorm, cubeMeansNorm_rpow _ hp]
  unfold descendantsAverage
  refine congrArg _ (Finset.sum_congr rfl fun T hT ↦ ?_)
  rw [cubeAverageVec_overlapCell hT]

private theorem measurePreserving_overlap (S : TriadicCube d) :
    MeasurePreserving (fun x : Vec d ↦ x + triadicCubeShift S)
      (normalizedCubeMeasure (overlapOrigin S)) (ScalarOverlap.normalizedCubeMeasure S) := by
  have hvol : ScalarOverlap.cubeVolume S = cubeVolume (overlapOrigin S) := by
    rw [cubeVolume_eq_scaleFactor_pow, cubeScaleFactor_overlapOrigin]
    rfl
  have h := (measurePreserving_addRight_restrict_translateSet (triadicCubeShift S)
    (cubeSet (overlapOrigin S))).smul_measure (ENNReal.ofReal (cubeVolume (overlapOrigin S))⁻¹)
  rw [← overlap_cubeSet_eq_translateSet, ← hvol] at h
  rw [normalizedCubeMeasure, ← hvol]
  exact h

/-- The oscillation on an overlapping cube is the one of the translate on the centred cube. -/
theorem overlapOscillation_eq_translate (S : TriadicCube d) (p : ℝ≥0∞) {u : Vec d → ℝ}
    (hu : AEStronglyMeasurable u (ScalarOverlap.normalizedCubeMeasure S)) :
    overlapOscillation S p u =
      eLpNorm (cubeFluctuation (overlapOrigin S) fun x ↦ u (x + triadicCubeShift S)) p
        (normalizedCubeMeasure (overlapOrigin S)) := by
  have h := measurePreserving_overlap S
  have hmean : cubeAverage (overlapOrigin S) (fun x ↦ u (x + triadicCubeShift S)) =
      ∫ y, u y ∂ScalarOverlap.normalizedCubeMeasure S := by
    rw [cubeAverage_eq_integral_normalizedCubeMeasure]
    exact h.integral_comp (Homeomorph.addRight _).measurableEmbedding u
  have hm : AEStronglyMeasurable (fun x ↦ u x - ∫ y, u y ∂ScalarOverlap.normalizedCubeMeasure S)
      (ScalarOverlap.normalizedCubeMeasure S) := hu.sub aestronglyMeasurable_const
  rw [overlapOscillation, ← eLpNorm_comp_measurePreserving hm h]
  refine congrArg (fun f ↦ eLpNorm f p _) (funext fun x ↦ ?_)
  rw [cubeFluctuation, hmean]
  rfl

/-- The mean of a field is controlled by the means over the children. -/
theorem cubeMeansNorm_zero_le_one (Q : TriadicCube d) {p : ℝ} (hp : 1 ≤ p) {F : Vec d → Vec d}
    (hF : ∀ i, IntegrableOn (fun x ↦ F x i) (cubeSet Q)) :
    cubeMeansNorm Q p F 0 ≤ cubeMeansNorm Q p F 1 := by
  have hp0 : 0 < p := by linarith
  set D := descendantsAtDepth Q 1
  have hD : (0 : ℝ) < D.card := by
    simp only [D, descendantsAtDepth_card]
    positivity
  have h0 : cubeMeansNorm Q p F 0 = vecNorm (cubeAverageVec Q F) := by
    have : descendantsAverage Q 0 (fun R ↦ vecNorm (cubeAverageVec R F) ^ p) =
        vecNorm (cubeAverageVec Q F) ^ p := by simp [descendantsAverage, descendantsAtDepth]
    rw [cubeMeansNorm, this, ← Real.rpow_mul (vecNorm_nonneg _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have havg : cubeAverageVec Q F = ∑ R ∈ D, (D.card : ℝ)⁻¹ • cubeAverageVec R F := by
    funext i
    rw [Finset.sum_apply, cubeAverageVec,
      cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q 1 _ (hF i),
      descendantsAverage, Finset.mul_sum]
    rfl
  have hnorm : vecNorm (cubeAverageVec Q F) ≤
      ∑ R ∈ D, (D.card : ℝ)⁻¹ * vecNorm (cubeAverageVec R F) := by
    rw [havg, vecNorm, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun R _ ↦ ?_))
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity), vecNorm]
  have hw : ∑ _R ∈ D, (D.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hD.ne']
  have hj := Real.arith_mean_le_rpow_mean D (fun _ ↦ (D.card : ℝ)⁻¹)
    (fun R ↦ vecNorm (cubeAverageVec R F)) (fun _ _ ↦ inv_nonneg.2 hD.le) hw
    (fun R _ ↦ vecNorm_nonneg _) hp
  rw [h0, cubeMeansNorm, descendantsAverage, Finset.mul_sum]
  exact hnorm.trans hj

/-- The multiscale Poincaré inequality on the overlapping cubes. -/
theorem exists_overlapOscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q S : TriadicCube d) (j : ℕ), S ∈ ScalarOverlap.centersAtDepth Q j →
      ∀ (u : H1Function (openCubeSet Q)) (q : ℝ), 2 ≤ q →
        overlapOscillation S (ENNReal.ofReal q) (fun x ↦ u x) ≤ ENNReal.ofReal (C * q) *
          ∑' k : ℕ, ENNReal.ofReal (cubeScaleFactor S / 3 ^ k * overlapMeansNorm S q u.grad k) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_one d
  refine ⟨C * 4, by positivity, fun Q S j hS u q hq ↦ ?_⟩
  set z := triadicCubeShift S
  set O := overlapOrigin S
  have hsub : translateSet z (openCubeSet O) ⊆ openCubeSet Q := by
    rw [← overlap_openCubeSet_eq_translateSet]
    exact ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hS
  have hopen : IsOpen (translateSet z (openCubeSet O)) := by
    rw [← overlap_openCubeSet_eq_translateSet]
    exact ScalarOverlap.isOpen_openCubeSet S
  set w : H1Function (openCubeSet O) := (u.restrict hopen hsub).untranslate z with hw
  have hSpos : 0 < cubeScaleFactor S := zpow_pos (by norm_num) _
  have hmeas : AEStronglyMeasurable (fun x ↦ u x) (ScalarOverlap.normalizedCubeMeasure S) := by
    have h1 : AEStronglyMeasurable (fun x ↦ u x) (volume.restrict (openCubeSet Q)) :=
      u.memL2.aestronglyMeasurable
    rw [ScalarOverlap.normalizedCubeMeasure, ScalarOverlap.cubeMeasure,
      ScalarOverlap.volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact (h1.mono_measure (Measure.restrict_mono
      (ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hS) le_rfl)).smul_measure _
  rw [overlapOscillation_eq_translate S _ hmeas]
  refine (h O w q hq).trans ?_
  have hgrad : w.grad = fun x ↦ u.grad (x + z) := rfl
  have hint : ∀ i, IntegrableOn (fun x ↦ w.grad x i) (cubeSet O) := fun i ↦ by
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    have : IsFiniteMeasure (volume.restrict (openCubeSet O)) := by
      rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top O).ne
    exact (w.gradMemL2 i).integrable (by norm_num)
  have h01 := cubeMeansNorm_zero_le_one O (p := q) (by linarith) hint
  set a : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (cubeScaleFactor S / 3 ^ k * overlapMeansNorm S q u.grad k) with ha
  have hsucc : ∀ k, ENNReal.ofReal ((cubeScaleFactor O / 3 ^ (k + 1)) ^ (1 : ℝ) *
      cubeMeansNorm O q w.grad (k + 1)) = a k := by
    intro k
    rw [Real.rpow_one, cubeScaleFactor_overlapOrigin, pow_succ', mul_div_mul_left _ _ (by norm_num)]
    rfl
  have hzero : ENNReal.ofReal ((cubeScaleFactor O / 3 ^ 0) ^ (1 : ℝ) *
      cubeMeansNorm O q w.grad 0) ≤ 3 * a 0 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ha, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one, cubeScaleFactor_overlapOrigin, pow_zero, div_one, div_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h01 (by positivity)
  rw [negBesovESeminorm_one, tsum_eq_zero_add' ENNReal.summable]
  simp only [hsucc]
  calc ENNReal.ofReal (C * q) * (ENNReal.ofReal ((cubeScaleFactor O / 3 ^ 0) ^ (1 : ℝ) *
        cubeMeansNorm O q w.grad 0) + ∑' k, a k)
      ≤ ENNReal.ofReal (C * q) * (3 * ∑' k, a k + ∑' k, a k) := by
        gcongr
        exact hzero.trans (mul_le_mul_right (ENNReal.le_tsum 0) 3)
    _ = ENNReal.ofReal (C * 4 * q) * ∑' k, a k := by
        rw [show C * 4 * q = C * q * 4 by ring, ENNReal.ofReal_mul (p := C * q) (by positivity),
          show ENNReal.ofReal 4 = 4 by norm_num]
        ring

end AnomalousScaling
