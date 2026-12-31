module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicGradientSubmean
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.CampanatoGeometry
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.BallPoincare
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInterior
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# Oscillation of harmonic gradients

An interior harmonic gradient has a Lipschitz bound in terms of its normalized
energy after subtraction of any constant vector.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory Metric
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem reg_ball_volume_pos (z : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < (volume (euclideanBall z r)).toReal :=
  lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hr))

private theorem reg_norm_sub_toEuc (x y : Vec d) :
    ‖toEuc x - toEuc y‖ = euclideanNorm (x - y) := by
  unfold euclideanNorm
  change _ = Real.sqrt (euclideanSqDist x y)
  rw [← norm_sq_toEuc_sub, Real.sqrt_sq (norm_nonneg _)]

private theorem reg_image_euclideanBall (z : Vec d) {r : ℝ} (hr : 0 < r) :
    toEuc '' euclideanBall z r = Metric.ball (toEuc z) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_euclideanBall_toEuc_iff y z hr).2 hy
  · intro hx
    refine ⟨toEuc.symm x, (mem_euclideanBall_toEuc_iff (toEuc.symm x) z hr).1 ?_,
      toEuc.apply_symm_apply x⟩
    rwa [toEuc.apply_symm_apply]

/-- Lipschitz control of the gradient of an arbitrary weakly harmonic function,
priced by its deviation from any constant slope on the larger ball. -/
theorem exists_harmonicGradient_lipschitz [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      ∀ (h : H1Function (euclideanBall z (8 * d * r))),
      IsUnitWeaklyHarmonicOn (euclideanBall z (8 * d * r)) h →
      ∃ g : Vec d → Vec d, g =ᵐ[volume.restrict (euclideanBall z (r / 2))] h.grad ∧
        ∀ (p : Vec d) (x y : Vec d), x ∈ euclideanBall z (r / 2) → y ∈ euclideanBall z (r / 2) →
          euclideanNorm (g x - g y) ≤ C * r⁻¹ *
            vectorNormalizedL2On (euclideanBall z (8 * d * r)) (fun w ↦ h.grad w - p) *
            euclideanNorm (x - y) := by
  let V₁ := (volume (smallContrastUnitBall d)).toReal
  let P := Real.sqrt ((4 : ℝ) ^ d / (V₁ * (1 / 2 : ℝ) ^ d))
  let T := Real.sqrt (V₁ * (2 * (d : ℝ)) ^ d)
  let A := unitMeanZeroPoincareConst d * 4 * (d : ℝ)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hA : 0 ≤ A := by
    have := unitMeanZeroPoincareConst_nonneg d
    dsimp [A]
    positivity
  have hC : 0 ≤ schauderConst d := schauderConst_nonneg d
  refine ⟨(d : ℝ) * 4 * schauderConst d * P * A * T, by positivity, ?_⟩
  intro z r hr h hh
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hR : 0 < 8 * (d : ℝ) * r := by positivity
  have hV : 0 < 4 * (d : ℝ) * r := by positivity
  have hr₂ : 0 < r / 2 := by positivity
  let U := euclideanBall z (8 * d * r)
  let V := euclideanBall z (4 * d * r)
  let W₂ := Metric.ball z (2 * r)
  let W := euclideanBall z (r / 2)
  have hVU : V ⊆ U := euclideanBall_subset_euclideanBall hV.le (by linarith)
  have hWV : W ⊆ V := euclideanBall_subset_euclideanBall hr₂.le (by nlinarith)
  have hW₂V : W₂ ⊆ V := (metricBall_subset_euclideanBall_dimension z (2 * r)).trans
    (euclideanBall_subset_euclideanBall (by positivity) (by linarith))
  have hinner : V ⊆ innerRegion U r := by
    intro x hx y hy
    have hxy := metricBall_subset_euclideanBall_dimension x (2 * r)
      (Metric.closedBall_subset_ball (by linarith : r < 2 * r) hy)
    apply euclideanBall_subset_of_center_distance_add_lt
      (by positivity : 0 ≤ (d : ℝ) * (2 * r)) _ hxy
    have hx' := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff x z hV).2 hx)
    rw [dist_eq_norm, reg_norm_sub_toEuc] at hx'
    linarith
  obtain ⟨v, hv, hhar, heq⟩ := exists_harmonicRepresentative_on (isOpen_euclideanBall z _) hh hr
    (isOpen_euclideanBall z _).measurableSet hinner
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z _
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    Homogenization.Book.Ch01.isFiniteMeasure_volumeMeasureOn_euclideanBall z _
  have hvGrad : euclideanGradient v =ᵐ[volume.restrict V] h.grad :=
    ae_eq_euclideanGradient_of_ae_eq_of_contDiff (isOpen_euclideanBall z _) hVU h
      (hv.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))) heq
  have hbw : ∀ x ∈ W, Metric.ball (toEuc x) r ⊆ toEuc '' V := by
    rw [show toEuc '' V = Metric.ball (toEuc z) (4 * d * r) from reg_image_euclideanBall z hV]
    intro x hx
    have hx' := Metric.mem_ball.1 ((mem_euclideanBall_toEuc_iff x z hr₂).2 hx)
    exact Metric.ball_subset_ball' (by nlinarith)
  have hbw₂ : ∀ x ∈ W, euclideanBall x (r / 2) ⊆ W₂ := by
    intro x hx y hy
    have hx' := Metric.mem_ball.1 (euclideanBall_subset_metricBall hr₂ hx)
    have hy' := Metric.mem_ball.1 (euclideanBall_subset_metricBall hr₂ hy)
    exact Metric.mem_ball.2 ((dist_triangle y x z).trans_lt (by linarith))
  have hPvol : ∀ x : Vec d,
      Real.sqrt ((volume W₂).toReal / (volume (euclideanBall x (r / 2))).toReal) ≤ P := by
    intro x
    rw [volume_metricBall_toReal z (by positivity : 0 < 2 * r),
      volume_euclideanBall_toReal_eq_unit_mul_pow x hr₂]
    dsimp [P, V₁]
    apply le_of_eq
    congr 1
    rw [show 2 * (2 * r) = 4 * r by ring, show r / 2 = (1 / 2) * r by ring, mul_pow, mul_pow]
    field_simp [hr.ne']
  have hvol : Real.sqrt ((volume U).toReal / (volume W₂).toReal) = T := by
    have hU : (volume U).toReal = V₁ * (8 * d * r) ^ d :=
      volume_euclideanBall_toReal_eq_unit_mul_pow z hR
    rw [hU, volume_metricBall_toReal z (by positivity : 0 < 2 * r)]
    dsimp [T]
    congr 1
    rw [show (8 * d * r : ℝ) = (2 * d) * (2 * (2 * r)) by ring, mul_pow]
    field_simp [hr.ne']
  let hh₂ := h.restrict isOpen_ball (hW₂V.trans hVU)
  have hW₂dom : IsOpenBoundedConvexDomain W₂ :=
    ⟨isOpen_ball, isBounded_ball.isBoundedDomain, convex_ball _ _⟩
  let : IsFiniteMeasure (volumeMeasureOn W₂) := hW₂dom.isFiniteMeasure_restrict_volume
  have hfun : v =ᵐ[volume.restrict W₂] hh₂.toFun :=
    heq.filter_mono (ae_mono (Measure.restrict_mono hW₂V le_rfl))
  have hdist : ∀ c : ℝ, ∀ p : Vec d,
      IntegrableOn (fun x ↦ (v x - affineEval c p x) ^ 2) W₂ := by
    intro c p
    let l := affineLiftH1 hW₂dom.isSobolevRegularDomain (0 : Vec d) c p
    refine ((hh₂ - l).memL2.integrable_sq).congr ?_
    filter_upwards [hfun] with x hx
    rw [hx, H1Function.sub_toFun, affineLiftH1_toFun, affineLift_eq_affineEval]
    simp [vecDot]
  refine ⟨euclideanGradient v, hvGrad.filter_mono (ae_mono (Measure.restrict_mono hWV le_rfl)), ?_⟩
  intro p x y hx hy
  let l := affineLiftH1 hW₂dom.isSobolevRegularDomain (0 : Vec d) 0 p
  let w := hh₂ - l
  let m := volumeAverage W₂ w.toFun
  have hres : affineExcessRaw W₂ v ≤ A * r * T *
      vectorNormalizedL2On U (fun x ↦ h.grad x - p) := by
    have hfit := affineExcessRaw_le_affineDistOn W₂ v m p
    have hnorm : affineDistOn W₂ v m p =
        normalizedL2On W₂ (fun x ↦ w.toFun x - volumeAverage W₂ w.toFun) := by
      apply normalizedL2On_congr_ae
      filter_upwards [hfun] with x hx
      have hw : w.toFun x = hh₂.toFun x - affineEval 0 p x := by
        simp only [w, H1Function.sub_toFun, l, affineLiftH1_toFun, affineLift_eq_affineEval]
        simp [vecDot]
      rw [hx, hw]
      simp only [affineEval, zero_add]
      change _ = _ - m
      ring
    rw [hnorm] at hfit
    have hgrad : w.grad = fun x ↦ h.grad x - p := by
      funext x
      simp [w, hh₂, l, H1Function.restrict]
    have hpo := normalizedL2On_metricBall_sub_average_le_vectorGradient z
      (by positivity : 0 < 2 * r) w
    rw [hgrad] at hpo
    have hrestrict := vectorNormalizedL2On_le_of_subset (hW₂V.trans hVU)
      (reg_ball_volume_pos z hR) (volume_metricBall_toReal_pos z (by positivity : 0 < 2 * r))
      (memHilbertVectorL2_hilbertifyVecField (h.grad_memVectorL2.sub
        (memVectorL2_const p)))
    change vectorNormalizedL2On W₂ (fun x ↦ h.grad x - p) ≤
      Real.sqrt ((volume U).toReal / (volume W₂).toReal) *
        vectorNormalizedL2On U (fun x ↦ h.grad x - p) at hrestrict
    rw [hvol] at hrestrict
    calc
      _ ≤ _ := hfit.trans hpo
      _ ≤ _ := mul_le_mul_of_nonneg_left hrestrict (by
        have := unitMeanZeroPoincareConst_nonneg d
        positivity)
      _ = _ := by dsimp [A]; ring
  have hLip := gradField_lipschitzOn_of_harmonic hhar (convex_euclideanBall z (r / 2))
    hr hP hbw hbw₂ (volume_metricBall_toReal_pos z (by positivity : 0 < 2 * r))
    (fun p _ ↦ reg_ball_volume_pos p hr₂) (fun p _ ↦ hPvol p) hdist x hx y hy
  change ‖euclideanGradient v x - euclideanGradient v y‖ ≤ _ at hLip
  have hdistxy : ‖x - y‖ ≤ euclideanNorm (x - y) := norm_le_euclideanNorm _
  calc
    _ ≤ (d : ℝ) * ‖euclideanGradient v x - euclideanGradient v y‖ :=
      euclideanNorm_le_dimension_mul_norm _
    _ ≤ (d : ℝ) * ((4 * schauderConst d * r⁻¹ * r⁻¹ * (P * affineExcessRaw W₂ v)) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hLip (by positivity)
    _ ≤ (d : ℝ) * ((4 * schauderConst d * r⁻¹ * r⁻¹ *
          (P * (A * r * T * vectorNormalizedL2On U (fun x ↦ h.grad x - p)))) *
          euclideanNorm (x - y)) := by
      have := affineExcessRaw_nonneg W₂ v
      have : 0 ≤ vectorNormalizedL2On U (fun x ↦ h.grad x - p) :=
        normalizedL2On_nonneg _ _
      gcongr
    _ = (d : ℝ) * 4 * schauderConst d * P * A * T * r⁻¹ *
        vectorNormalizedL2On U (fun x ↦ h.grad x - p) * euclideanNorm (x - y) := by
      field_simp [hr.ne']

end

end AnomalousScaling.LocalStability.Reg
