module

public import AZCondensed.Prelim.Interior.Regularity
public import Algsuperdiff.Section5.Support.BallAverageRepresentative
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Algsuperdiff.Section5.Support.SolutionSelector
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The interior convergence step for the continuous model

Convergence in measure and a common local Hölder modulus imply locally uniform
convergence. The point values are the ball-average representatives.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.Section5.Support
open scoped ENNReal Topology

namespace AZCondensed.Prelim

variable {d : ℕ} {U : Set (Vec d)}

private theorem interior_ballAverage_eq (hU : IsOpen U) {f v : Vec d → ℝ}
    (hv : ContinuousOn v U) (hae : v =ᵐ[volume.restrict U] f) :
    Set.EqOn (ballAverageLimit (U.indicator f)) v U := by
  intro x hx
  have ht := tendsto_setAverage_ball_of_continuousOn hU hv hx
    (r := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply Tendsto.limUnder_eq
  refine ht.congr' ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with n hn
  have hsub : Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ U :=
    (Metric.ball_subset_ball hn.le).trans hball
  rw [setAverage_eq, setAverage_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with y hy hyB
  rw [Set.indicator_of_mem (hsub hyB), hy]

private theorem interior_tendstoLocallyUniformlyOn_of_holder
    {v : Option ℕ → Vec d → ℝ}
    (hH : ∀ z ∈ U, ∃ r > 0, euclideanBall z r ⊆ U ∧
      ∃ C : ℝ, ∀ i, EuclideanHolderBoundOn (euclideanBall z r) (1 / 2) C (v i))
    (hm : TendstoInMeasure (volume.restrict U) (fun n ↦ v (some n)) atTop (v none)) :
    TendstoLocallyUniformlyOn (fun n ↦ v (some n)) (v none) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨r, hr, hrU, C, hC⟩ := hH z hz
  let ρ := min (r / 2) ((ε / (5 * (|C| + 1))) ^ 2)
  have hq : 0 < ε / (5 * (|C| + 1)) := by positivity
  have hρ : 0 < ρ := lt_min (half_pos hr) (sq_pos_of_pos hq)
  have hsub : euclideanBall z ρ ⊆ euclideanBall z r :=
    euclideanBall_subset_euclideanBall hρ.le ((min_le_left _ _).trans_lt (by linarith))
  have hcenter := center_mem_euclideanBall z hr
  have hosc (i : Option ℕ) (y : Vec d) (hy : y ∈ euclideanBall z ρ) :
      dist (v i y) (v i z) < ε / 5 := by
    have hnorm : euclideanNorm (y - z) < ρ := by
      have hh : euclideanSqDist y z < ρ ^ 2 := hy
      rw [euclideanSqDist_eq_euclideanDist_sq, euclideanDist] at hh
      exact (sq_lt_sq₀ (euclideanNorm_nonneg _) hρ.le).mp hh
    have hpow : euclideanNorm (y - z) ^ (1 / 2 : ℝ) ≤ ε / (5 * (|C| + 1)) := by
      rw [← Real.sqrt_eq_rpow]
      calc
        Real.sqrt (euclideanNorm (y - z)) ≤ Real.sqrt ((ε / (5 * (|C| + 1))) ^ 2) :=
          Real.sqrt_le_sqrt (hnorm.le.trans (min_le_right _ _))
        _ = _ := Real.sqrt_sq hq.le
    rw [Real.dist_eq]
    calc
      |v i y - v i z| ≤ C * euclideanNorm (y - z) ^ (1 / 2 : ℝ) := hC i y (hsub hy) z hcenter
      _ ≤ |C| * (ε / (5 * (|C| + 1))) :=
        mul_le_mul (le_abs_self C) hpow (Real.rpow_nonneg (euclideanNorm_nonneg _) _) (abs_nonneg _)
      _ < ε / 5 := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hε]
  let B := euclideanBall z ρ
  have hBU : B ⊆ U := hsub.trans hrU
  have hBpos : 0 < (volume.restrict U) B := by
    rw [Measure.restrict_apply (isOpen_euclideanBall z ρ).measurableSet, Set.inter_eq_left.mpr hBU]
    exact (isOpen_euclideanBall z ρ).measure_pos volume ⟨z, center_mem_euclideanBall z hρ⟩
  have hm' := tendstoInMeasure_iff_norm.mp hm (ε / 5) (by positivity)
  refine ⟨B, mem_nhdsWithin_of_mem_nhds ((isOpen_euclideanBall z ρ).mem_nhds
    (center_mem_euclideanBall z hρ)), ?_⟩
  filter_upwards [hm'.eventually (gt_mem_nhds hBpos)] with n hn
  obtain ⟨y, hyB, hy⟩ : ∃ y ∈ B, ‖v (some n) y - v none y‖ < ε / 5 := by
    by_contra! h
    exact (not_le_of_gt hn) (measure_mono h)
  have hny := hosc (some n) y hyB
  have hy0 := hosc none y hyB
  intro x hx
  have hnx := hosc (some n) x hx
  have hx0 := hosc none x hx
  rw [Real.dist_eq] at hny hy0 hnx hx0 ⊢
  rw [Real.norm_eq_abs] at hy
  have h1 := abs_lt.mp hny
  have h2 := abs_lt.mp hy0
  have h3 := abs_lt.mp hnx
  have h4 := abs_lt.mp hx0
  have h5 := abs_lt.mp hy
  rw [abs_lt]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

private theorem interior_equicontinuousOn_of_locallyUniformly {X E : Type*}
    [TopologicalSpace X] [PseudoMetricSpace E] {S : Set X} (hS : IsOpen S)
    {f : Option ℕ → X → E} (hc : ∀ i, ContinuousOn (f i) S)
    (ht : TendstoLocallyUniformlyOn (fun n ↦ f (some n)) (f none) atTop S) :
    EquicontinuousOn f S := by
  intro x hx
  rw [EquicontinuousWithinAt, hS.nhdsWithin_eq hx]
  change EquicontinuousAt f x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨W, hW, htail⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp ht (ε / 3) (by positivity) x hx
  rw [hS.nhdsWithin_eq hx] at hW
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hxW := mem_of_mem_nhds hW
  have hlim : ∀ᶠ y in 𝓝 x, dist (f none x) (f none y) < ε / 3 := by
    have hcont := (hc none).continuousAt (hS.mem_nhds hx)
    filter_upwards [hcont.tendsto (Metric.ball_mem_nhds (f none x) (show 0 < ε / 3 by positivity))] with y hy
    exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hy)
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, dist (f (some n) x) (f (some n) y) < ε := by
    rw [eventually_all_finset]
    intro n _
    have hcont := (hc (some n)).continuousAt (hS.mem_nhds hx)
    filter_upwards [hcont.tendsto (Metric.ball_mem_nhds (f (some n) x) hε)] with y hy
    exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hy)
  filter_upwards [hW, hlim, hfin] with y hy hy0 hyfin
  intro i
  cases i with
  | none => exact hy0.trans (by linarith)
  | some n =>
    by_cases hn : N ≤ n
    · have hnx := hN n hn x hxW
      have hny := hN n hn y hy
      rw [dist_comm] at hnx
      have h := (dist_triangle (f (some n) x) (f none x) (f (some n) y)).trans
        (add_le_add_right (dist_triangle (f none x) (f none y) (f (some n) y)) _)
      linarith only [h, hnx, hny, hy0]
    · exact hyfin n (Finset.mem_range.mpr (lt_of_not_ge hn))

/-- The locally uniform convergence step for continuous scalar-skew coefficients
with a common local modulus of continuity. This also applies to solutions with
arbitrary Sobolev boundary data after the energy convergence step. -/
theorem weakSolution_tendsto_locallyUniformlyOn_of_continuous [NeZero d] (hd : 2 ≤ d)
    (hU : IsOpen U) {ν : ℝ} (hν : 0 < ν) (a : Option ℕ → CoeffField d)
    (hc : ∀ i, Continuous (a i)) (hs : ∀ i x, symmPart (a i x) = ν • (1 : Mat d))
    (hcoeff : TendstoLocallyUniformlyOn (fun n ↦ a (some n)) (a none) atTop U)
    (u : Option ℕ → H1Function U) (g : Vec d → HilbertVec d) (hg : MemLp g ⊤ (volume.restrict U))
    (hu : ∀ i, IsMatrixDivFormWeakSolutionZerothOrderOn (a i) U (u i) 0 (fun x ↦ (g x).toVec))
    (hval : Tendsto (fun n ↦ (u (some n)).toScalarL2) atTop (𝓝 (u none).toScalarL2))
    (hgrad : Tendsto (fun n ↦ (u (some n)).gradToHilbertVectorL2) atTop (𝓝 (u none).gradToHilbertVectorL2)) :
    let v := fun i ↦ ballAverageLimit (U.indicator (u i).toFun)
    (∀ i, ContinuousOn (v i) U ∧ v i =ᵐ[volume.restrict U] (u i).toFun) ∧
      TendstoLocallyUniformlyOn (fun n ↦ v (some n)) (v none) atTop U := by
  let v := fun i ↦ ballAverageLimit (U.indicator (u i).toFun)
  have hb : Bornology.IsBounded (Set.range fun n : ℕ ↦ (u (some n)).gradToHilbertVectorL2) :=
    Metric.isBounded_range_of_tendsto _ hgrad
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  let G := max C ‖(u none).gradToHilbertVectorL2‖
  have hG (i : Option ℕ) : ‖(u i).gradToHilbertVectorL2‖ ≤ G := by
    cases i with
    | none => exact le_max_right _ _
    | some n => exact (hC _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hcoef := matrixToHilbertOperator.uniformContinuous.comp_tendstoLocallyUniformlyOn hcoeff
  have heq := interior_equicontinuousOn_of_locallyUniformly hU
    (fun i ↦ (matrixToHilbertOperator.continuous.comp (hc i)).continuousOn) hcoef
  obtain ⟨w, hw, hH⟩ := model_weakSolution_localHolder_family hd hU hν a hc hs heq u g hg hu G hG
  have he (i : Option ℕ) : Set.EqOn (v i) (w i) U := interior_ballAverage_eq hU (hw i).1 (hw i).2
  have hvae (i : Option ℕ) : v i =ᵐ[volume.restrict U] (w i) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact he i hx
  refine ⟨fun i ↦ ⟨(hw i).1.congr (he i), (hvae i).trans (hw i).2⟩, ?_⟩
  apply interior_tendstoLocallyUniformlyOn_of_holder (v := v)
  · intro z hz
    obtain ⟨r, hr, hsub, K, hK⟩ := hH z hz
    refine ⟨r, hr, hsub, K, fun i x hx y hy ↦ ?_⟩
    rw [he i (hsub hx), he i (hsub hy)]
    exact hK i x hx y hy
  · have hm := tendstoInMeasure_of_tendsto_Lp hval
    have hv (i : Option ℕ) : ((u i).toScalarL2 : Vec d → ℝ) =ᵐ[volume.restrict U] v i :=
      ((u i).coeFn_toScalarL2.trans (hw i).2.symm).trans (hvae i).symm
    exact (hm.congr_left fun n ↦ hv (some n)).congr_right (hv none)

end AZCondensed.Prelim
