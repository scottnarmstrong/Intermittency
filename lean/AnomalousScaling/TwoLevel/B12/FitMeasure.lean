module

public import AnomalousScaling.LocalStability.Exact.Readout
public import AnomalousScaling.Frozen.cube_isDomain
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Probability weights for the fit slope

The negative coordinate of the affine-slope readout flux gives the
probability density in AZ 09:407.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open AnomalousScaling.LocalStability Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoLevel_cube_second_moment (z : Vec d) (l : ℤ) (i : Fin d) :
    ∫ x in cube z l, (x i - z i) ^ 2 = ((3 : ℝ) ^ l) ^ (d + 2) / 12 := by
  let s : ℝ := 3 ^ l
  have hs : 0 < s := by positivity
  let a : Vec d := fun j ↦ z j - s / 2
  have hC : cube z l = axisCube a s := by
    rw [show cube z l = Metric.ball z (s / 2) from azDipole_cube_eq_ball z l]
    ext x
    rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hs), axisCube, Set.mem_univ_pi]
    change (∀ j, dist (x j) (z j) < s / 2) ↔ ∀ j, a j < x j ∧ x j < a j + s
    refine forall_congr' fun j ↦ ?_
    dsimp only [a]
    rw [Real.dist_eq, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hC]
  have h := setIntegral_axisCube_centered_mul a hs i i
  have ha : axisCubeCenter a s i = z i := by
    change z i - s / 2 + s / 2 = z i
    ring
  simp only [ha, ite_true, ← pow_two] at h
  rw [h, pow_add]
  ring

/-- The probability measure for the coordinate `i` of the affine fit on a cube. -/
@[expose] noncomputable def fitSlopeMeasure (z : Vec d) (l : ℤ) (i : Fin d) : Measure (Vec d) :=
  (volume.restrict (cube z l)).withDensity
    (fun x ↦ ENNReal.ofReal (-readoutFlux z l (basisVec i) x i))

private theorem twoLevel_readout_coordinate (z : Vec d) (l : ℤ) (i : Fin d)
    {x : Vec d} (hx : x ∈ cube z l) :
    -readoutFlux z l (basisVec i) x i =
      (6 / ((3 : ℝ) ^ l) ^ (d + 2)) * ((((3 : ℝ) ^ l) / 2) ^ 2 - (x i - z i) ^ 2) := by
  have hv : (volume (cube z l)).toReal = ((3 : ℝ) ^ l) ^ d :=
    (show cube z l = Metric.ball z ((3 : ℝ) ^ l / 2) from azDipole_cube_eq_ball z l).symm ▸
      azDipole_volume_real_ball z (zpow_pos (by norm_num) _)
  rw [readoutFlux, Set.indicator_of_mem hx, basisVec_apply, ite_eq_left rfl, mul_one, hv,
    neg_mul, mul_comm 2 l, zpow_mul, zpow_ofNat, zpow_neg, pow_add]
  rw [show (3 : ℝ) ^ (l * 2) = ((3 : ℝ) ^ l) ^ 2 by rw [zpow_mul, zpow_ofNat]]
  field_simp
  ring

private theorem twoLevel_readout_coordinate_nonneg (z : Vec d) (l : ℤ) (i : Fin d) (x : Vec d) :
    0 ≤ -readoutFlux z l (basisVec i) x i := by
  by_cases hx : x ∈ cube z l
  · rw [twoLevel_readout_coordinate z l i hx]
    have hb : x ∈ Metric.ball z ((3 : ℝ) ^ l / 2) :=
      (show cube z l = _ from azDipole_cube_eq_ball z l) ▸ hx
    have hh := (dist_le_pi_dist x z i).trans (Metric.mem_ball.1 hb).le
    rw [Real.dist_eq] at hh
    exact mul_nonneg (by positivity) (sub_nonneg.2 (sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2))
  · simp only [readoutFlux, Set.indicator_of_notMem hx, Pi.zero_apply, neg_zero, le_refl]

/-- Integrating against the fit measure is the corresponding weighted spatial integral. -/
theorem integral_fitSlopeMeasure (z : Vec d) (l : ℤ) (i : Fin d) (F : Vec d → ℝ) :
    ∫ x, F x ∂fitSlopeMeasure z l i = ∫ x in cube z l, (-readoutFlux z l (basisVec i) x i) * F x := by
  rw [fitSlopeMeasure, integral_withDensity_eq_integral_toReal_smul₀]
  · simp only [ENNReal.toReal_ofReal (twoLevel_readout_coordinate_nonneg z l i _), smul_eq_mul]
  · exact ((memLp_pi_iff.1 (memLp_readoutFlux z l (basisVec i)) i).restrict
      (cube z l)).aemeasurable.neg.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- The readout weight has total mass one. -/
theorem isProbabilityMeasure_fitSlopeMeasure (z : Vec d) (l : ℤ) (i : Fin d) :
    IsProbabilityMeasure (fitSlopeMeasure z l i) := by
  let s : ℝ := 3 ^ l
  have hs : 0 < s := by positivity
  let w (x : Vec d) := -readoutFlux z l (basisVec i) x i
  have h0 := twoLevel_readout_coordinate_nonneg z l i
  have hv : (volume (cube z l)).toReal = s ^ d :=
    (show cube z l = Metric.ball z (s / 2) from azDipole_cube_eq_ball z l).symm ▸
      azDipole_volume_real_ball z hs
  have hV := cube_isDomain z l
  have : IsFiniteMeasure (volume.restrict (cube z l)) :=
    isFiniteMeasure_restrict.2 hV.2.1.measure_lt_top.ne
  have hi : IntegrableOn (fun x : Vec d ↦ (x i - z i) ^ 2) (cube z l) := by
    have hc : Continuous (fun x : Vec d ↦ (x i - z i) ^ 2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact hV.2.1.isCompact_closure).mono_set subset_closure
  have he : ∫ x in cube z l, w x = 1 := by
    rw [setIntegral_congr_fun hV.1.measurableSet (fun _ hx ↦ twoLevel_readout_coordinate z l i hx),
      integral_const_mul, integral_sub (integrable_const _) hi, twoLevel_cube_second_moment,
      setIntegral_const, smul_eq_mul, measureReal_def, hv]
    change 6 / s ^ (d + 2) * (s ^ d * (s / 2) ^ 2 - s ^ (d + 2) / 12) = 1
    rw [pow_add]
    field_simp
    ring
  have hw : IntegrableOn w (cube z l) := by
    refine (((integrable_const ((s / 2) ^ 2)).sub hi).const_mul (6 / s ^ (d + 2))).congr ?_
    exact ae_restrict_of_forall_mem hV.1.measurableSet fun _ hx ↦
      (twoLevel_readout_coordinate z l i hx).symm
  refine ⟨?_⟩
  rw [fitSlopeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall h0), he,
    ENNReal.ofReal_one]

/-- The fit measure is concentrated on its cube. -/
theorem ae_mem_cube_fitSlopeMeasure (z : Vec d) (l : ℤ) (i : Fin d) :
    ∀ᵐ x ∂fitSlopeMeasure z l i, x ∈ cube z l :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (cube_isDomain z l).1.measurableSet)

/-- The coordinate of the affine fit is the average of that gradient coordinate against its
probability weight, including for a zero-trace function on a larger cube. -/
theorem affineSlope_eq_integral_fitSlopeMeasure [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {z : Vec d} {l : ℤ} (hsub : cube z l ⊆ U)
    (u : ZeroTraceSobolev U) (i : Fin d) :
    affineSlope (cube z l) (cube_isDomain z l)
        (((Lp.memLp u.toL2).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp u.toL2) i =
      ∫ x, hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x i ∂fitSlopeMeasure z l i := by
  let V := cube z l
  let U₀ := (Lp.memLp u.toL2).mono_measure (Measure.restrict_mono hsub le_rfl)
  let v := U₀.toLp u.toL2
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  have hfit := integral_readoutDensity_mul_eq_vecDot_affineSlope (cube_isDomain z l) v (basisVec i)
  rw [vecDot_basisVec_left] at hfit
  have hval : (∫ x in V, readoutDensity z l (basisVec i) x * v x) =
      ∫ x in V, readoutDensity z l (basisVec i) x * u.toL2 x :=
    integral_congr_ae (U₀.coeFn_toLp.mono fun _ hx ↦ congrArg (_ * ·) hx)
  have hd : (∫ x in U, readoutDensity z l (basisVec i) x * u.toL2 x) =
      ∫ x in V, readoutDensity z l (basisVec i) x * u.toL2 x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hsub
      (fun x hx ↦ by
        have hx' : x ∉ cube z l := hx.2
        simp only [readoutDensity, Set.indicator_of_notMem hx', zero_mul])
  have hg (x : Vec d) : vecDot (readoutFlux z l (basisVec i) x) (G x) =
      readoutFlux z l (basisVec i) x i * G x i := by
    by_cases hx : x ∈ cube z l
    · simp [readoutFlux, Set.indicator_of_mem hx, vecDot, basisVec_apply, mul_ite, ite_mul]
    · simp [readoutFlux, Set.indicator_of_notMem hx, vecDot]
  have h := integral_readoutDensity_mul_eq_neg_flux hU hsub (basisVec i) u
  change (∫ x in U, readoutDensity z l (basisVec i) x * u.toL2 x) =
    -(∫ x in U, vecDot (readoutFlux z l (basisVec i) x) (G x)) at h
  simp only [hg, ← integral_neg, ← neg_mul] at h
  have hgr : (∫ x in U, -readoutFlux z l (basisVec i) x i * G x i) =
      ∫ x in V, -readoutFlux z l (basisVec i) x i * G x i :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hsub
      (fun x hx ↦ by
        have hx' : x ∉ cube z l := hx.2
        simp only [readoutFlux, Set.indicator_of_notMem hx', Pi.zero_apply, neg_zero, zero_mul])
  rw [hd, hgr] at h
  rw [integral_fitSlopeMeasure, ← h, ← hval]
  exact hfit.symm


end AnomalousScaling.TwoLevel
