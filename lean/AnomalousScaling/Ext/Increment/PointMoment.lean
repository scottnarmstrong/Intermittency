module

public import AnomalousScaling.Ext.Increment.Telescope
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Moment control of point values from excess estimates

AZ, Section 14, lines 169–173. A growth factor at most two per triadic step is summable after
recovering the length factor.
-/

public section

open MeasureTheory Homogenization Filter Algsuperdiff.Section4.Support
open scoped ENNReal Topology

namespace AnomalousScaling

open TwoLevel

/-- The difference between the continuous value and the first triadic
average has a moment bound obtained by summing the errors at finer scales. -/
theorem inc_point_sub_average {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (n : ℤ) (hx : x ∈ U) (hsub : cube x n ⊆ U)
    {v : Ω → Vec d → ℝ} (hvm : Measurable (Function.uncurry v))
    (hvc : ∀ ω, ContinuousOn (v ω) U) (hvi : ∀ ω, IntegrableOn (v ω) U)
    (hvL : ∀ ω, MemLp (v ω) 2 (volume.restrict U))
    {B : ℝ} (hB : 0 ≤ B)
    {Z : ℕ → Ω → ℝ} (hZn : ∀ k, eLpNorm (Z k) q μ ≤ ENNReal.ofReal (B * (2 : ℝ) ^ k))
    (hZ : ∀ᵐ ω ∂μ, ∀ k : ℕ, affineExcessScaled (n - (k : ℤ)) (cube x (n - (k : ℤ))) (v ω) ≤ Z k ω) :
    eLpNorm (fun ω ↦ v ω x - volumeAverage (cube x n) (v ω)) q μ ≤
      ENNReal.ofReal (3 * (Real.sqrt ((3 : ℝ) ^ d) + 1) * (3 : ℝ) ^ n * B) := by
  let i (k : ℕ) := n - (k : ℤ)
  let A (k : ℕ) (ω : Ω) := volumeAverage (cube x (i k)) (v ω)
  let F (ω : Ω) := v ω x
  have hA (k : ℕ) : Measurable (A k) :=
    (hvm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cube x (i k)))).measurable.const_mul _
  have hF : Measurable F := hvm.comp (measurable_id.prodMk measurable_const)
  have hε (k : ℕ) : (3 : ℝ) ^ (i k) / 2 = ((3 : ℝ) ^ n / 2) * (1 / 3 : ℝ) ^ k := by
    dsimp only [i]
    rw [zpow_sub₀ three_ne_zero, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    ring
  have hεlim : Tendsto (fun k ↦ (3 : ℝ) ^ (i k) / 2) atTop (𝓝[>] 0) := by
    simp_rw [hε]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun _ ↦ by
      exact mul_pos (by positivity) (pow_pos (by norm_num) _)⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (show (1 / 3 : ℝ) < 1 by norm_num)).const_mul ((3 : ℝ) ^ n / 2)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ A k ω) atTop (𝓝 (F ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have h := (tendsto_increment_ballAverage hU (hvc ω) (hvi ω) (EventuallyEq.refl _ _) hx).comp hεlim
    have he (k : ℕ) : A k ω = ⨍ y in Metric.ball x ((3 : ℝ) ^ (i k) / 2), v ω y := by
      simp only [A, Block.blk_cube_eq_ball, volumeAverage, setAverage_eq, smul_eq_mul, measureReal_def]
    simpa only [Function.comp_def, ← he] using h
  let K := Real.sqrt ((3 : ℝ) ^ d) + 1
  have hK : 0 ≤ K := by positivity
  have hstep (k : ℕ) : eLpNorm (A (k + 1) - A k) q μ ≤
      ENNReal.ofReal (K * (3 : ℝ) ^ n * B) * ENNReal.ofReal (2 / 3 : ℝ) ^ k := by
    have hj : i (k + 1) + 1 = i k := by dsimp [i]; ring
    have hcube : cube x (i k) ⊆ U :=
      (compare_cube_mono x (by dsimp [i]; omega : i k ≤ n)).trans hsub
    have hZ' : ∀ᵐ ω ∂μ, ‖(A (k + 1) - A k) ω‖ ≤ ((K * (3 : ℝ) ^ (i k)) • Z k) ω := by
      filter_upwards [hZ] with ω hω
      have h := inc_average_sub_parent_le x (i (k + 1))
        (by rw [hj]; exact (hvL ω).mono_measure (Measure.restrict_mono hcube le_rfl))
      rw [hj] at h
      have hraw := hω k
      change affineExcessScaled (i k) (cube x (i k)) (v ω) ≤ Z k ω at hraw
      rw [affineExcessScaled, zpow_neg, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hraw
      change |volumeAverage (cube x (i (k + 1))) (v ω) -
        volumeAverage (cube x (i k)) (v ω)| ≤ (K * (3 : ℝ) ^ (i k)) * Z k ω
      simpa only [mul_assoc, mul_comm (Z k ω)] using
        h.trans (mul_le_mul_of_nonneg_left hraw hK)
    have hcoef : 0 ≤ K * (3 : ℝ) ^ (i k) := by positivity
    have hnorm := eLpNorm_mono_ae_real (p := q)
      ((hA (k + 1)).aestronglyMeasurable.sub (hA k).aestronglyMeasurable) hZ'
    refine hnorm.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hcoef]
    refine (mul_le_mul_right (hZn k) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hcoef, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [i]
    rw [zpow_sub₀ three_ne_zero, zpow_natCast, div_pow]
    ring
  have H := inc_eLpNorm_telescope hq (fun k ↦ (hA k).aestronglyMeasurable)
    hF.aestronglyMeasurable hlim
  have hzero : i 0 = n := by simp [i]
  change eLpNorm (fun ω ↦ F ω - volumeAverage (cube x n) (v ω)) q μ ≤ _
  have heq : (fun ω ↦ F ω - volumeAverage (cube x n) (v ω)) = F - A 0 := by
    funext ω
    simp only [Pi.sub_apply, A, hzero]
  rw [heq]
  refine H.trans ((ENNReal.tsum_le_tsum hstep).trans_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < 1 - (2 / 3 : ℝ)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [K]
  ring

end AnomalousScaling
