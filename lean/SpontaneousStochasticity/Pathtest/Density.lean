module

public import SpontaneousStochasticity.Pathtest.Tests
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Extending identities for dense tuples of spatial test functions -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped BoundedContinuousFunction ZeroAtInfty Topology

variable {d k : ℕ}

private theorem continuous_pathTestSpatial (Q : PathLaw d) (s : Fin k → ℝ) :
    Continuous (fun f : Fin k → C₀(Vec d, ℝ) ↦
      ∫ w, pathTestProduct (fun i ↦ (f i).toBCF) w s ∂Q.toMeasure) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply continuousAt_of_dominated (bound := fun _ ↦ ∏ i, (‖f i‖ + 1))
  · exact Eventually.of_forall fun g ↦
      ((continuous_pathTestProduct (fun i ↦ (g i).toBCF)).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · have hn (i : Fin k) : ∀ᶠ g : Fin k → C₀(Vec d, ℝ) in 𝓝 f, ‖g i‖ < ‖f i‖ + 1 :=
      ((continuous_apply i).norm.continuousAt.eventually_lt continuousAt_const) (lt_add_one _)
    filter_upwards [eventually_all.mpr hn] with g hg
    exact Eventually.of_forall fun w ↦
      (norm_pathTestProduct_le _ w s).trans (Finset.prod_le_prod₀
        (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by
          rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact (hg i).le))
  · exact integrable_const _
  · refine Eventually.of_forall fun w ↦ Continuous.continuousAt ?_
    exact continuous_finsetProd _ fun i _ ↦
      (((BoundedContinuousFunction.lipschitz_eval_const _).continuous).comp
        ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp (continuous_apply i)

private noncomputable def pathTestCutoff (n : ℕ) (x : Vec d) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

private theorem pathTestCutoff_mem (n : ℕ) (x : Vec d) : pathTestCutoff n x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem pathTestCutoff_eq_one (n : ℕ) (x : Vec d) (h : ‖x‖ ≤ (n : ℝ)) :
    pathTestCutoff n x = 1 := by
  unfold pathTestCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private noncomputable def pathTestCutData (n : ℕ) (f : Vec d →ᵇ ℝ) : C₀(Vec d, ℝ) where
  toFun x := pathTestCutoff n x * f x
  continuous_toFun := by
    refine (show Continuous (pathTestCutoff n) by unfold pathTestCutoff; fun_prop).mul f.continuous
  zero_at_infty' := by
    have hc : HasCompactSupport (fun x ↦ pathTestCutoff n x * f x) := by
      apply HasCompactSupport.intro' (isCompact_closedBall (0 : Vec d) ((n : ℝ) + 1))
        Metric.isClosed_closedBall
      intro x hx
      have h : (n : ℝ) + 1 ≤ ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using (not_le.mp
          (show ¬ dist x (0 : Vec d) ≤ (n : ℝ) + 1 from hx)).le
      simp only [pathTestCutoff, max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr h)),
        zero_mul]
    have he := (hasCompactSupport_iff_eventuallyEq.mp hc).symm
    rw [coclosedCompact_eq_cocompact] at he
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (he.mono fun _ hx ↦ hx)

private theorem pathTest_cutData_tendsto (Q : PathLaw d) (s : Fin k → ℝ)
    (f : Fin k → Vec d →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ w, pathTestProduct (fun i ↦ (pathTestCutData n (f i)).toBCF) w s
      ∂Q.toMeasure) atTop (𝓝 (∫ w, pathTestProduct f w s ∂Q.toMeasure)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ∏ i, ‖f i‖)
  · intro n
    exact ((continuous_pathTestProduct (fun i ↦ (pathTestCutData n (f i)).toBCF)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n ↦ Eventually.of_forall fun w ↦ by
      rw [pathTestProduct, Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      let x := ContinuousPath.coordinateProcess (pathTestTime s i) w
      change |pathTestCutoff n x * f i x| ≤ ‖f i‖
      have h := pathTestCutoff_mem n x
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans ((f i).norm_coe_le_norm x)
  · exact Eventually.of_forall fun w ↦ by
      apply tendsto_const_nhds.congr'
      have hn (i : Fin k) : ∀ᶠ n : ℕ in atTop,
          ‖ContinuousPath.coordinateProcess (pathTestTime s i) w‖ ≤ (n : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖ContinuousPath.coordinateProcess (pathTestTime s i) w‖
        exact (eventually_ge_atTop N).mono fun n hn ↦ hN.trans (Nat.cast_le.mpr hn)
      filter_upwards [eventually_all.mpr hn] with n hn
      unfold pathTestProduct
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change _ = pathTestCutoff n _ * _
      rw [pathTestCutoff_eq_one n _ (hn i), one_mul]

/-- At fixed observation times, agreement on tuples from a dense set in `C₀`
extends to all bounded continuous data. -/
theorem pathTest_observation_eq_of_dense (Q₁ Q₂ : PathLaw d) (s : Fin k → ℝ)
    (V : Set C₀(Vec d, ℝ)) (hV : Dense V)
    (h : ∀ g : Fin k → C₀(Vec d, ℝ), (∀ i, g i ∈ V) →
      (∫ w, pathTestProduct (fun i ↦ (g i).toBCF) w s ∂Q₁.toMeasure) =
      ∫ w, pathTestProduct (fun i ↦ (g i).toBCF) w s ∂Q₂.toMeasure)
    (f : Fin k → Vec d →ᵇ ℝ) :
    (∫ w, pathTestProduct f w s ∂Q₁.toMeasure) =
      ∫ w, pathTestProduct f w s ∂Q₂.toMeasure := by
  have hd : Dense (univ.pi (fun _ : Fin k ↦ V)) := dense_pi univ fun _ _ ↦ hV
  have hall (g : Fin k → C₀(Vec d, ℝ)) :
      (∫ w, pathTestProduct (fun i ↦ (g i).toBCF) w s ∂Q₁.toMeasure) =
      ∫ w, pathTestProduct (fun i ↦ (g i).toBCF) w s ∂Q₂.toMeasure :=
    closure_minimal (fun g (hg : g ∈ univ.pi (fun _ : Fin k ↦ V)) ↦
      h g fun i ↦ hg i (mem_univ i))
      (isClosed_eq (continuous_pathTestSpatial Q₁ s) (continuous_pathTestSpatial Q₂ s)) (hd g)
  refine tendsto_nhds_unique (pathTest_cutData_tendsto Q₁ s f) ?_
  exact (pathTest_cutData_tendsto Q₂ s f).congr fun n ↦ (hall _).symm

end SpontaneousStochasticity.Pathtest
