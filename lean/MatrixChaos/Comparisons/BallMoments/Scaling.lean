module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Separable.KernelEst.Integrability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Scaling the singular integral on a ball

The pair kernel has degree `-a`, while the product of the two spatial measures has degree
`2d`. -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ}

private noncomputable abbrev SpatialPair (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private noncomputable def spatialBallPair (d : ℕ) (r : ℝ) : Set (SpatialPair d) :=
  ball 0 r ×ˢ ball 0 r

private noncomputable def pairPower (a : ℝ) (p : SpatialPair d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a))

private theorem measurable_pairPower (a : ℝ) : Measurable (pairPower (d := d) a) := by
  unfold pairPower
  fun_prop

private theorem scale_ballPair {r : ℝ} (hr : 0 < r) :
    (fun p : SpatialPair d => r • p) ⁻¹' spatialBallPair d r = spatialBallPair d 1 := by
  ext p
  have h (x : EuclideanSpace ℝ (Fin d)) : r • x ∈ ball 0 r ↔ x ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
      show r * ‖x‖ < r ↔ ‖x‖ < 1 by
        conv_lhs => rhs; rw [← mul_one r]
        exact mul_lt_mul_iff_right₀ hr]
  exact and_congr (h p.1) (h p.2)

private theorem pairPower_smul (a : ℝ) {r : ℝ} (hr : 0 < r) (p : SpatialPair d) :
    pairPower a (r • p) = ENNReal.ofReal (r ^ (-a)) * pairPower a p := by
  change ENNReal.ofReal (‖r • p.1 - r • p.2‖ ^ (-a)) = _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  rfl

private theorem setLIntegral_pairPower_scale (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ p in spatialBallPair d r, pairPower a p =
      ENNReal.ofReal (r ^ (2 * (d : ℝ) - a)) *
        ∫⁻ p in spatialBallPair d 1, pairPower a p := by
  let T : SpatialPair d ≃ᵐ SpatialPair d :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv
  let μ : Measure (SpatialPair d) := volume
  have : μ.IsAddHaarMeasure := by
    change (volume : Measure (SpatialPair d)).IsAddHaarMeasure
    rw [Measure.volume_eq_prod]
    infer_instance
  have hmap : μ.map T = ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))) • μ := by
    change μ.map (r • ·) = _
    rw [Measure.map_addHaar_smul μ hr.ne', Module.finrank_prod, finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)), ← Real.rpow_natCast,
      ← Real.rpow_neg hr.le, Nat.cast_add, two_mul]
  have hpre : T ⁻¹' spatialBallPair d r = spatialBallPair d 1 := scale_ballPair hr
  have hchange : ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))) *
        (∫⁻ p in spatialBallPair d r, pairPower a p ∂μ) =
      ENNReal.ofReal (r ^ (-a)) * ∫⁻ p in spatialBallPair d 1, pairPower a p ∂μ := by
    change ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))) •
      (∫⁻ p in spatialBallPair d r, pairPower a p ∂μ) = _
    rw [← lintegral_smul_measure, ← Measure.restrict_smul, ← hmap, T.restrict_map, hpre,
      lintegral_map_equiv]
    simp_rw [show ∀ p : SpatialPair d, T p = r • p from fun _ => rfl, pairPower_smul a hr]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfactor : ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))) *
      ENNReal.ofReal (r ^ (2 * (d : ℝ) - a)) = ENNReal.ofReal (r ^ (-a)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
    congr 2
    ring
  rw [← hfactor, mul_assoc] at hchange
  have hc : ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] using
    congrArg (fun z => (ENNReal.ofReal (r ^ (-(2 * (d : ℝ)))))⁻¹ * z) hchange

private theorem pairPower_unit_pos (hd : 1 ≤ d) (a : ℝ) :
    0 < ∫⁻ p in spatialBallPair d 1, pairPower a p := by
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (ball 0 1)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hρ : ρ Set.univ ≠ 0 := by
    change volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1) Set.univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have : NeZero (ρ.prod ρ) := ⟨fun h => by
    have hz : (ρ.prod ρ) (Set.univ ×ˢ Set.univ) = 0 := by simp [h]
    rw [Measure.prod_prod] at hz
    exact mul_ne_zero hρ hρ hz⟩
  have hne : ∀ᵐ p ∂ρ.prod ρ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (.of_forall fun x => (ae_restrict_of_ae (Measure.ae_ne volume x)).mono fun _ hy => hy.symm)
  rw [spatialBallPair, Measure.volume_eq_prod, ← Measure.prod_restrict]
  change 0 < ∫⁻ p, pairPower a p ∂ρ.prod ρ
  refine pos_iff_ne_zero.2 fun hz => ?_
  have hzero := (lintegral_eq_zero_iff (measurable_pairPower a)).1 hz
  obtain ⟨p, hp, hz⟩ := (hne.and hzero).exists
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
    (norm_pos_iff.2 (sub_ne_zero.2 hp)) _)).ne' hz

/-- For an integrable power singularity, the ball-pair integral is a positive constant
times the radius to the power `2d - a`. -/
theorem exists_ball_pair_power_scaling (hd : 1 ≤ d) {a : ℝ} (ha : a < d) :
    ∃ I : ℝ, 0 < I ∧ ∀ r : ℝ, 0 < r →
      ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a))
        ∂((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r)).prod
          (volume.restrict (ball 0 r))) = ENNReal.ofReal (I * r ^ (2 * d - a)) := by
  let J := ∫⁻ p in spatialBallPair d 1, pairPower a p
  have hJpos : 0 < J := pairPower_unit_pos hd a
  have hJi : IntegrableOn (fun p : SpatialPair d => ‖p.1 - p.2‖ ^ (-a)) (spatialBallPair d 1) :=
    ((Separable.integrable_norm_sub_rpow_neg_iff hd (isCompact_closedBall (0 :
      EuclideanSpace ℝ (Fin d)) 1) (nonempty_ball.2 one_pos |>.mono ball_subset_interior_closedBall)
      a).2 ha).mono_set (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hJfin : J ≠ ∞ := hJi.lintegral_lt_top.ne
  refine ⟨J.toReal, ENNReal.toReal_pos hJpos.ne' hJfin, fun r hr => ?_⟩
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  change (∫⁻ p in spatialBallPair d r, pairPower a p) = _
  rw [setLIntegral_pairPower_scale a hr]
  change ENNReal.ofReal (r ^ (2 * (d : ℝ) - a)) * J = _
  calc
    _ = ENNReal.ofReal (r ^ (2 * (d : ℝ) - a)) * ENNReal.ofReal J.toReal := by
      rw [ENNReal.ofReal_toReal hJfin]
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_comm]

/-- Points in a ball of radius less than one half are almost everywhere separated by less than
one, under the product of the restricted spatial measures. -/
theorem ae_ball_pair_norm_sub_lt_one {r : ℝ} (hr : r < 1 / 2) :
    ∀ᵐ p ∂((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r)).prod
      (volume.restrict (ball 0 r))), ‖p.1 - p.2‖ < 1 := by
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (ball 0 r)
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt (by fun_prop) measurable_const)).2 ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
  rw [mem_ball_zero_iff] at hx hy
  exact (norm_sub_le x y).trans_lt (by linarith)

end MatrixChaos.Comparisons
