module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Local.Base.Comparison
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Frozen.localComparison_caccioppoli

/-!
# The two local estimates for the `L¹` Caccioppoli inequality

Let `R = x + □_i`, let `1 + ℰ_{1/32}(R; a - H, σ) ≤ Z`, and let `u` solve `∇ · a∇u = 0` in `R`. On a
subcube of `R` of scale `i - N` the error is at most `C 3^{N/32} Z`. Hence the `L²` Caccioppoli
inequality holds on every subcube, and the oscillation inequality on every triadic subcube, with a
loss which is a power of `3^N` (`sections/07-levels.tex:67-79`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On volumeAverage_sq_nonneg)

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

private theorem sub_skew_elliptic {U : Set (Vec d)} {a : CoeffField d} {H : Mat d}
    [IsFiniteMeasure (volume.restrict U)] (ha : IsUniformlyElliptic U a)
    (hH : matTranspose H = -H) : IsUniformlyElliptic U fun p ↦ a p - H := by
  have hn : matTranspose (-H) = -(-H) := (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
  simpa only [sub_eq_add_neg] using ha.add_constant_skew hn

private theorem volumeAverage_cube_eq (c : Vec d) (k : ℤ) (f : Vec d → ℝ) :
    volumeAverage (cube c k) f = (((3 : ℝ) ^ k) ^ d)⁻¹ * ∫ p in cube c k, f p := by
  rw [volumeAverage, TwoLevel.chain_volume_cube]

/-- The square of the normalized oscillation, in terms of an integral. -/
private theorem cubeOscillation_sq (c : Vec d) (k : ℤ) (f : Vec d → ℝ) :
    cubeOscillation (cube c k) k f ^ 2 = ((3 : ℝ) ^ (-k)) ^ 2 * ((((3 : ℝ) ^ k) ^ d)⁻¹ *
      ∫ p in cube c k, (f p - volumeAverage (cube c k) f) ^ 2) := by
  rw [cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt (volumeAverage_sq_nonneg _ _),
    volumeAverage_cube_eq c k fun p ↦ (f p - volumeAverage (cube c k) f) ^ 2]

/-- **The `L²` Caccioppoli inequality on a subcube.** -/
theorem exists_energy_core_le (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) u 0 →
      ∀ (y : Vec d) (N : ℕ), cube y (i - N) ⊆ cube x i → ∀ r : ℝ,
        ν * ∫ p in cube y (i - N - 2), vecNormSq (u.grad p) ≤
          C * 3 ^ N * Z ^ 4 * σ * ((3 : ℝ) ^ (-(i - N))) ^ 2 *
            ∫ p in cube y (i - N), (u.toFun p - r) ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK⟩ := localComparison_caccioppoli d hd
  set κ := Real.sqrt (Algsuperdiff.Section4.Provider.ExcessDecay.offGridStabilityConst d (1 / 8) (1 / 32)) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  refine ⟨(K ^ 2 + 1) * (1 + κ) ^ 4, by positivity,
    fun x i a ha ν hν hs H hH σ Z hσ hZ u hu y N hy r ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = i - N := ⟨_, rfl⟩
  rw [← hk] at hy ⊢
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hb := sub_skew_elliptic ha hH
  have hE0 := homogErrorS_nonneg (s := 1 / 32) (by norm_num) 1 x i (fun p ↦ a p - H) σ
  have hZ1 : 1 ≤ Z := by linarith
  -- the error on the subcube
  have hoff := compare_homogErrorS_offGrid (y := x) (w := y - x) (k := k) (n := i) hb hσ
    (t := 1 / 8) (u := 1 / 32) (by norm_num) (by norm_num) (by norm_num) (by lia)
    (by rwa [add_sub_cancel])
  rw [add_sub_cancel, ← hκ, show ((i : ℝ) - (k : ℝ)) = N by rw [hk]; push_cast; ring] at hoff
  set E := homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ
  set F := homogErrorS (1 / 8) 1 y k (fun p ↦ a p - H) σ
  have hF0 : 0 ≤ F := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  set t := (3 : ℝ) ^ ((1 / 32 : ℝ) * N) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have ht4 : t ^ 4 ≤ 3 ^ N := by
    rw [ht, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hFZ : 1 + F ≤ (1 + κ) * t * Z := by
    have h1 : κ * (t * E) ≤ κ * (t * Z) := by gcongr; linarith
    have h2 : 1 ≤ t * Z := one_le_mul_of_one_le_of_one_le ht1 hZ1
    calc 1 + F ≤ t * Z + κ * (t * Z) := by linarith
      _ = _ := by ring
  -- the equation on the subcube
  have hsk : ∀ᵐ p ∂volume.restrict (cube y k), symmPart (a p - H) = ν • (1 : Mat d) :=
    (ae_restrict_of_ae_restrict_of_subset hy hs).mono fun p hp ↦
      (FirstOrder.foSymmPart_sub hH).trans hp
  have hsol := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
    (cube_isDomain y k).1 hy ((localBase_solution_sub_skew hH u).2 hu)
  have h := hK y k _ (compare_isUniformlyElliptic_mono hb hy) ν hν hsk σ hσ _ hsol
  change (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube y (k - 2))
    fun p ↦ vecNormSq (u.grad p))) ≤ K * (1 + F) ^ 2 * cubeOscillation (cube y k) k u.toFun at h
  -- its square
  set A := volumeAverage (cube y (k - 2)) fun p ↦ vecNormSq (u.grad p) with hA
  have hA0 : 0 ≤ A := compare_average_nonneg fun _ ↦ vecNormSq_nonneg _
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hν.le, Real.sq_sqrt hA0, mul_pow,
    inv_mul_le_iff₀ hσ, cubeOscillation_sq] at h2
  have hmem : MemLp u.toFun 2 (volume.restrict (cube y k)) :=
    u.memL2.mono_measure (Measure.restrict_mono hy le_rfl)
  have hv : (volume (cube y k)).toReal ≠ 0 := by
    rw [TwoLevel.chain_volume_cube]; positivity
  have h3 := compare_average_sq_sub_le hv (volume_cube_lt_top y k).ne hmem r
  rw [volumeAverage_cube_eq y k fun p ↦ (u.toFun p - volumeAverage (cube y k) u.toFun) ^ 2,
    volumeAverage_cube_eq y k fun p ↦ (u.toFun p - r) ^ 2] at h3
  set J := ∫ p in cube y k, (u.toFun p - r) ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : ν * A ≤ σ * ((K ^ 2 + 1) * ((1 + κ) ^ 4 * 3 ^ N * Z ^ 4) *
      (((3 : ℝ) ^ (-k)) ^ 2 * ((((3 : ℝ) ^ k) ^ d)⁻¹ * J))) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hσ.le)
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      (by positivity)
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    calc (1 + F) ^ (2 * 2) ≤ ((1 + κ) * t * Z) ^ 4 := pow_le_pow_left₀ (by positivity) hFZ 4
      _ = (1 + κ) ^ 4 * t ^ 4 * Z ^ 4 := by ring
      _ ≤ _ := by gcongr
  have h5 : ∫ p in cube y (k - 2), vecNormSq (u.grad p) = ((3 : ℝ) ^ (k - 2)) ^ d * A := by
    rw [hA, volumeAverage, TwoLevel.chain_volume_cube, mul_inv_cancel_left₀ (by positivity)]
  have h6 : ((3 : ℝ) ^ (k - 2)) ^ d ≤ ((3 : ℝ) ^ k) ^ d :=
    pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by lia)) d
  rw [h5]
  calc ν * (((3 : ℝ) ^ (k - 2)) ^ d * A) = ((3 : ℝ) ^ (k - 2)) ^ d * (ν * A) := by ring
    _ ≤ ((3 : ℝ) ^ k) ^ d * (ν * A) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ ≤ ((3 : ℝ) ^ k) ^ d * _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- **The oscillation inequality on a triadic subcube.** -/
theorem exists_oscillation_cell_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) u 0 →
      ∀ (N : ℕ) (z : Fin d → ℤ), z ∈ cellIndex d (i - N) i →
        σ * ∫ p in cube (x + latticePt (i - N) z) (i - N), (u.toFun p -
            volumeAverage (cube (x + latticePt (i - N) z) (i - N)) u.toFun) ^ 2 ≤
          C * ((3 : ℝ) ^ ((1 / 32 : ℝ) * N) * Z) ^ 2 * ((3 : ℝ) ^ (i - N)) ^ 2 *
            (ν * ∫ p in cube (x + latticePt (i - N) z) (i - N), vecNormSq (u.grad p)) := by
  obtain ⟨C, hC, HC⟩ := exproj_osc (d := d)
  refine ⟨C, hC, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu N z hz ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hy := (cube_cellPartition (n := i - N) (k := i) (by lia) x).2.1 z hz
  have herr := homogErrorS_subcube_le (R := (1 : Mat d)) (one_mem _) (x := x) (l := i)
    (a := fun p ↦ a p - H) (by rw [compare_rotCube_one]; exact sub_skew_elliptic ha hH)
    (s := 1 / 32) (by norm_num) hσ N hz
  change homogErrorS _ _ (x + latticePt (i - N) z) _ _ _ ≤ _ at herr
  change cube (x + latticePt (i - N) z) (i - N) ⊆ _ at hy
  set y := x + latticePt (i - N) z
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = i - N := ⟨_, rfl⟩
  rw [← hk] at hy herr ⊢
  set t := (3 : ℝ) ^ ((1 / 32 : ℝ) * N)
  have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have hE : 1 + homogErrorS (1 / 32) 1 y k (fun p ↦ a p - H) σ ≤ t * Z := by
    have h1 := mul_le_mul_of_nonneg_left hZ (zero_le_one.trans ht1)
    linarith
  have h := HC y k a
  rw [compare_rotCube_one] at h
  have h := h (compare_isUniformlyElliptic_mono ha hy) ν hν
    (ae_restrict_of_ae_restrict_of_subset hy hs) H hH σ (t * Z) hσ hE _
    (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
      (cube_isDomain y k).1 hy hu)
  change σ * cubeOscillation (cube y k) k u.toFun ^ 2 ≤ C * (t * Z) ^ 2 *
    (ν * volumeAverage (cube y k) fun p ↦ vecNormSq (u.grad p)) at h
  rw [cubeOscillation_sq, volumeAverage_cube_eq y k fun p ↦ vecNormSq (u.grad p), zpow_neg] at h
  set J := ∫ p in cube y k, (u.toFun p - volumeAverage (cube y k) u.toFun) ^ 2
  set G := ∫ p in cube y k, vecNormSq (u.grad p)
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos k
  have h4 := mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ k) ^ d * ((3 : ℝ) ^ k) ^ 2)
  calc σ * J = ((3 : ℝ) ^ k) ^ d * ((3 : ℝ) ^ k) ^ 2 *
        (σ * ((((3 : ℝ) ^ k)⁻¹) ^ 2 * ((((3 : ℝ) ^ k) ^ d)⁻¹ * J))) := by field_simp
    _ ≤ _ := h4
    _ = _ := by field_simp

end ScalarMultifractal.Levels.LOne
