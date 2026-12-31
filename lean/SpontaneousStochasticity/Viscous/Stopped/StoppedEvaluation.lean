module

public import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
import MarkovProcess.Path.OptionalStopping
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # Evaluation and scalar loads on stopped paths -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.StoppedDirichlet
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
  {Q : Set (Vec d)} {x : Vec d}

/-- At starts inside the cube, the law is carried by paths whose stopped
evaluation stays in the closure. -/
theorem ae_viscous_stopped_mem_closure (hM : IsStrongMarkovPathFamily L K)
    (hQ : IsOpen Q) (t : NNReal) (hx : x ∈ Q) :
    ∀ᵐ w ∂(L x).toMeasure, w (ContinuousPath.exitTimeTrunc Q t w) ∈ closure Q := by
  have hstart : ∀ᵐ w ∂(L x).toMeasure, w 0 = x :=
    (mem_ae_iff_prob_eq_one ((ContinuousPath.measurable_coordinateProcess 0)
      (measurableSet_singleton x))).mpr (hM.2.2.1 x)
  filter_upwards [hstart] with w hw
  by_cases ht : w ∈ survivalEvent Q t
  · rw [exitTimeTrunc_of_mem_survivalEvent ht]
    exact subset_closure (ContinuousPath.mem_of_lt_exitTime Q w t ht)
  · rw [exitTimeTrunc_of_notMem_survivalEvent ht]
    have hfin : ContinuousPath.exitTime Q w ≠ ⊤ :=
      ((not_lt.mp ht).trans_lt ENNReal.coe_lt_top).ne
    exact frontier_subset_closure
      (ContinuousPath.coordinate_exitTime_mem_frontier Q hQ w (hw ▸ hx) hfin)

/-- Continuity on the ambient space gives integrability at a stopped endpoint
whenever the stopped support is compact. -/
theorem integrable_viscous_stopped_eval (hM : IsStrongMarkovPathFamily L K)
    (hQ : IsOpen Q) (hc : IsCompact (closure Q)) (t : NNReal) (hx : x ∈ Q)
    {v : Vec d → ℝ} (hv : Continuous v) :
    Integrable (fun w => v (w (ContinuousPath.exitTimeTrunc Q t w))) (L x).toMeasure := by
  obtain ⟨C, hC⟩ := (hc.image hv.norm).bddAbove
  refine Integrable.of_bound
    (hv.measurable.comp (ContinuousPath.measurable_eval_stoppingTime_borel _
      (ContinuousPath.isStoppingTime_exitTimeTrunc Q hQ t))).aestronglyMeasurable C ?_
  filter_upwards [ae_viscous_stopped_mem_closure hM hQ t hx] with w hw
  exact hC ⟨_, hw, rfl⟩

private theorem mem_before_exit_of_mem_Ico_stopped (w : ContinuousPath (Vec d))
    (t : NNReal) {s : ℝ} (hs : s ∈ Ico 0 (ContinuousPath.exitTimeTrunc Q t w : ℝ)) :
    w (Real.toNNReal s) ∈ Q := by
  refine ContinuousPath.mem_of_lt_exitTime Q w _ ?_
  change ENNReal.ofReal s < ContinuousPath.exitTime Q w
  have h := (ENNReal.ofReal_lt_coe_iff hs.1).mpr hs.2
  rw [ContinuousPath.coe_exitTimeTrunc_ennreal] at h
  exact h.trans_le (min_le_left _ _)

/-- An ambient continuous load can be read directly on the stopped interval
when the cube datum is its restriction. -/
theorem cubeStoppedIntegral_eq_interval_of_eqOn (t : NNReal) (f : Q →ᵇ ℝ)
    {G : Vec d → ℝ} (hG : ∀ y (hy : y ∈ Q), f ⟨y, hy⟩ = G y)
    (w : ContinuousPath (Vec d)) :
    cubeStoppedIntegral Q t f w =
      ∫ s in (0 : ℝ)..(ContinuousPath.exitTimeTrunc Q t w : ℝ), G (w (Real.toNNReal s)) := by
  rw [cubeStoppedIntegral_eq_interval,
    intervalIntegral.integral_of_le NNReal.zero_le_coe,
    intervalIntegral.integral_of_le NNReal.zero_le_coe,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  have hmem := mem_before_exit_of_mem_Ico_stopped w t hs
  rw [extendCubeDatum_apply, dite_eq_left hmem]
  exact hG _ hmem

/-- Linearity in the bounded continuous cube load, path by path. -/
theorem cubeStoppedIntegral_sub (z : Vec d) (r : ℝ) (t : NNReal)
    (f g : openCube z r →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    cubeStoppedIntegral (openCube z r) t (f - g) w =
      cubeStoppedIntegral (openCube z r) t f w - cubeStoppedIntegral (openCube z r) t g w := by
  let Q := openCube z r
  let T := ContinuousPath.exitTimeTrunc Q t w
  have hInt (F : Q →ᵇ ℝ) : IntegrableOn
      (fun s : ℝ => extendCubeDatum Q F (w (Real.toNNReal s))) (Ioc 0 (T : ℝ)) := by
    refine IntegrableOn.of_bound (C := ‖F‖) measure_Ioc_lt_top ?_ (ae_of_all _ fun s => ?_)
    · exact ((measurable_extendCubeDatum z r F).comp
        (w.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
    · exact (Real.norm_eq_abs _).trans_le (abs_extendCubeDatum_le_norm z r F _)
  simp only [cubeStoppedIntegral_eq_interval, intervalIntegral.integral_of_le NNReal.zero_le_coe]
  rw [← integral_sub (hInt f) (hInt g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [Q]
  simp only [extendCubeDatum_apply]
  by_cases hs : w (Real.toNNReal s) ∈ openCube z r
  · simp only [dite_eq_left hs, BoundedContinuousFunction.sub_apply]
  · simp only [dite_eq_right hs, sub_zero]

end

end SpontaneousStochasticity.Viscous
