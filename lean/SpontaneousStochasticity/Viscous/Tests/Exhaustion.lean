module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Cubes
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.FractionalNecas.OpenCube
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exhaustion of the killed path tests on Euclidean paths -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Set Pathtest Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal

variable {d k : ℕ}

theorem viscous_wholeSpaceCube_eq_openCube (d m : ℕ) :
    wholeSpaceCube d m = openCube 0 (2 * (3 : ℝ) ^ m) := by
  rw [FractionalNecas.necas_cube_eq_axisCube]
  unfold wholeSpaceCube
  congr 1
  funext i
  simp only [FractionalNecas.necasCubeCorner, Pi.zero_apply, zero_sub]
  ring

private theorem eventually_subset_wholeSpaceCube {S : Set (Vec d)} (hS : IsCompact S) :
    ∀ᶠ m : ℕ in atTop, S ⊆ wholeSpaceCube d m := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hS.isBounded
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hp.eventually_gt_atTop R] with m hm x hx
  refine mem_wholeSpaceCube_iff.mpr fun i ↦ abs_lt.mp ?_
  have hnorm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hR hx
  exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt (hnorm.trans hm)

private theorem eventually_lt_wholeSpaceCube_exitTime (w : ContinuousPath (Vec d)) (t : NNReal) :
    ∀ᶠ m : ℕ in atTop, (t : ℝ≥0∞) < ContinuousPath.exitTime (wholeSpaceCube d m) w := by
  have heq : Iic t = Icc 0 t := by ext s; simp
  have hc : IsCompact (w '' Iic t) := heq ▸ isCompact_Icc.image w.continuous
  filter_upwards [eventually_subset_wholeSpaceCube hc] with m hm
  rw [← not_le, ContinuousPath.exitTime_le_iff_mem_hitsSetBy _
    (isOpenBoundedConvexDomain_wholeSpaceCube d m).isOpen]
  rintro ⟨s, hs⟩
  exact hs (hm ⟨s, s.property, rfl⟩)

open Classical in
private noncomputable def exhaustionIntegrand (m : ℕ) (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) : ℝ :=
  if ENNReal.ofReal (∑ i, s i) < ContinuousPath.exitTime (wholeSpaceCube d m) w then
    pathTestWeight (fun i ↦ lam i) s * pathTestProduct f w s
  else 0

private theorem viscousPathTest_exhaustionIntegral (m : ℕ)
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    viscousPathTest (wholeSpaceCube d m) lam f w =
      ∫ s in Ici 0, exhaustionIntegrand m lam f w s := by
  classical
  unfold viscousPathTest killedPathTest
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
  unfold exhaustionIntegrand
  split_ifs with h
  · congr 1
    unfold pathTestProduct
    exact Finset.prod_congr rfl fun i _ ↦ dite_eq_left (pathTest_observation_mem w s hs h i)
  · rfl

private theorem norm_exhaustionIntegrand_le (m : ℕ) (lam : Fin k → PositiveShift)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) (s : Fin k → ℝ) :
    ‖exhaustionIntegrand m lam f w s‖ ≤ pathTestWeight (fun i ↦ lam i) s * ∏ i, ‖f i‖ := by
  unfold exhaustionIntegrand
  split_ifs
  · rw [norm_mul, Real.norm_eq_abs (pathTestWeight _ _),
      abs_of_nonneg (show 0 ≤ pathTestWeight (fun i ↦ lam i) s from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (norm_pathTestProduct_le f w s) (Real.exp_pos _).le
  · rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private theorem measurable_exhaustionIntegrand (m : ℕ) (lam : Fin k → PositiveShift)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    Measurable (exhaustionIntegrand m lam f w) := by
  classical
  have ht : Continuous (fun s : Fin k → ℝ ↦ ∑ i, s i) := by fun_prop
  exact Measurable.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp ht.measurable) measurable_const)
    (((continuous_pathTestWeight _).mul
      ((continuous_pathTestProduct f).comp (continuous_const.prodMk continuous_id))).measurable)
    measurable_const

private theorem tendsto_viscousPathTest_wholeSpaceCube (lam : Fin k → PositiveShift)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    Tendsto (fun m ↦ viscousPathTest (wholeSpaceCube d m) lam f w) atTop
      (𝓝 (viscousPathTest univ lam f w)) := by
  simp_rw [viscousPathTest_exhaustionIntegral, viscousPathTest_univ, pathTest]
  refine tendsto_integral_of_dominated_convergence
    (fun s ↦ pathTestWeight (fun i ↦ lam i) s * ∏ i, ‖f i‖)
    (fun m ↦ (measurable_exhaustionIntegrand m lam f w).aestronglyMeasurable)
    ((integrableOn_pathTestWeight _ fun i ↦ (lam i).property).mul_const _)
    (fun m ↦ Eventually.of_forall (norm_exhaustionIntegrand_le m lam f w)) ?_
  refine Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_wholeSpaceCube_exitTime w (Real.toNNReal (∑ i, s i))] with m hm
  exact (ite_eq_left hm).symm

/-- Killed expectations along the cubic exhaustion converge for every Euclidean
continuous-path law. -/
theorem tendsto_integral_viscousPathTest_wholeSpaceCube (P : PathLaw d)
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) :
    Tendsto (fun m ↦ ∫ w, viscousPathTest (wholeSpaceCube d m) lam f w ∂P.toMeasure) atTop
      (𝓝 (∫ w, viscousPathTest univ lam f w ∂P.toMeasure)) := by
  let B (s : Fin k → ℝ) := pathTestWeight (fun i ↦ lam i) s * ∏ i, ‖f i‖
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∫ s in Ici 0, B s)
    (fun m ↦ (measurable_viscousPathTest
      (isOpenBoundedConvexDomain_wholeSpaceCube d m).isOpen lam f).aestronglyMeasurable)
    (integrable_const _) ?_ (Eventually.of_forall (tendsto_viscousPathTest_wholeSpaceCube lam f))
  intro m
  refine Eventually.of_forall fun w ↦ ?_
  rw [viscousPathTest_exhaustionIntegral]
  exact norm_integral_le_of_norm_le
    ((integrableOn_pathTestWeight _ fun i ↦ (lam i).property).mul_const _)
    (Eventually.of_forall (norm_exhaustionIntegrand_le m lam f w))

end SpontaneousStochasticity.Viscous
