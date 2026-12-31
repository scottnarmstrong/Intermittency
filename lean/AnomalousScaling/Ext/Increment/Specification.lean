module

public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# Evaluation of the increment vector

AZ Section 14.2, lines 119–124. Both endpoints are interior to the solution
domain, where the coordinate solutions determine the solution for any slope.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise Topology

namespace AnomalousScaling

variable {d : ℕ}

/-- The two points used in an increment are interior to the parent cube. -/
theorem increment_endpoints_mem_cube {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2))
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    let x := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
    x ∈ cube (latticePt n z) l ∧ x + r • e' ∈ cube (latticePt n z) l := by
  intro x
  have hz0 : latticePt n (z' - z) ∈ cube (0 : Vec d) (l - 2) := by
    rw [cube, zero_vadd]
    exact hz
  have hsub : latticePt n z' - latticePt n z = latticePt n (z' - z) := by
    ext i
    simp only [latticePt, Pi.smul_apply, Pi.sub_apply, Int.cast_sub, smul_eq_mul, mul_sub]
  rw [cube, TwoLevel.azDipole_cube_eq_ball, Metric.mem_ball, dist_eq_norm, sub_zero, ← hsub] at hz0
  have hϑ : ‖ϑ.1‖ < (1 : ℝ) / 2 := by
    have hball : cube (0 : Vec d) 0 = Metric.ball 0 (1 / 2) := by
      simpa only [cube, zpow_zero] using TwoLevel.azDipole_cube_eq_ball (0 : Vec d) 0
    exact mem_ball_zero_iff.1 (hball ▸ ϑ.2)
  have hscale : (3 : ℝ) ^ n ≤ 3 ^ (l - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hrscale : r ≤ (3 : ℝ) ^ (l - 2) :=
    hr'.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hlarge : (3 : ℝ) ^ (l - 2) * 9 = 3 ^ l := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hpos : (0 : ℝ) < 3 ^ (l - 2) := by positivity
  have hx : ‖x - latticePt n z‖ < (3 : ℝ) ^ (l - 2) := by
    dsimp only [x]
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith only [hz0, hscale, mul_lt_mul_of_pos_left hϑ (zpow_pos (by norm_num : (0 : ℝ) < 3) n)]
  have he : ‖r • e'‖ ≤ 3 ^ (l - 2) := by
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left ((norm_le_vecNorm e').trans_eq he') hr).trans
      (by simpa only [mul_one] using hrscale)
  simp only [cube, TwoLevel.azDipole_cube_eq_ball, Metric.mem_ball, dist_eq_norm]
  refine ⟨hx.trans (by linarith only [hlarge, hpos]), ?_⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx, he, hlarge, hpos])

/-- At each admissible pair of points, the two ball averages converge separately. -/
theorem incrementVector_spec [NeZero d] {ν : ℝ} (hν : 0 < ν) (n l : ℤ) (hl : n + 2 ≤ l)
    (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (l - 2))
    (r : ℝ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d)
    (ϑ : cube (0 : Vec d) 0) (hd : 2 ≤ d) :
    ∀ ξ : Vec d,
      let x₀ := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
      let x₁ := x₀ + r • e'
      let u := TwoLevel.solutionFun (cube (latticePt n z) l) (cube_isDomain _ l)
        (coeffField ν l ω) (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1) ξ 0
      ∃ s₀ s₁ : ℝ,
        Tendsto (fun ε ↦ ⨍ y in Metric.ball x₀ ε, u y) (𝓝[>] 0) (𝓝 s₀) ∧
        Tendsto (fun ε ↦ ⨍ y in Metric.ball x₁ ε, u y) (𝓝[>] 0) (𝓝 s₁) ∧
        vecDot (incrementVector hν n l hl z z' hz ϑ r hr e' he' ω) ξ = (s₁ - s₀) / r := by
  classical
  intro ξ x₀ x₁ u
  let U := cube (latticePt n z) l
  let hU := cube_isDomain (latticePt n z) l
  let a := coeffField ν l ω
  let ha := coeffField_isUniformlyElliptic hν l ω hU.2.1
  let F (i : Fin d) := TwoLevel.solutionFun U hU a ha (Pi.single i 1) 0
  have hx : x₀ ∈ U ∧ x₁ ∈ U :=
    increment_endpoints_mem_cube hl hz ϑ ((zpow_pos (by norm_num) _).trans hr.1).le hr.2 he'
  have hex (i : Fin d) : ∃ v : Vec d → ℝ, ContinuousOn v U ∧ IntegrableOn v U ∧
      v =ᵐ[volume.restrict U] F i :=
    exists_cutoffSolution_continuousOn hd (LocalStability.isOpenBoundedConvexDomain_cube _ _)
      hU hν l ω (Pi.single i 1)
  choose v hvc hvi hva using hex
  let V : Vec d → ℝ := fun x ↦ ∑ i, ξ i * v i x
  have hVc : ContinuousOn V U :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hvc i)
  have hVi : IntegrableOn V U :=
    integrable_finsetSum _ fun i _ ↦ (hvi i).const_mul (ξ i)
  have hVa : u =ᵐ[volume.restrict U] V := by
    refine (solutionFun_ae_sum_single hU ha ξ).trans ?_
    filter_upwards [ae_all_iff.2 hva] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (ξ i * ·) (hx i).symm
  have hvalue (x : Vec d) (hm : x ∈ U) (i : Fin d) :
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ⨍ y in Metric.ball x ε, F i y) = v i x :=
    (tendsto_increment_ballAverage hU.1 (hvc i) (hvi i) (hva i).symm hm).limUnder_eq
  refine ⟨V x₀, V x₁, tendsto_increment_ballAverage hU.1 hVc hVi hVa hx.1,
    tendsto_increment_ballAverage hU.1 hVc hVi hVa hx.2, ?_⟩
  change (∑ i, ((limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ⨍ y in Metric.ball x₁ ε, F i y) -
    limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ⨍ y in Metric.ball x₀ ε, F i y)) / r) * ξ i) =
      (V x₁ - V x₀) / r
  simp_rw [hvalue x₀ hx.1, hvalue x₁ hx.2]
  unfold V
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end AnomalousScaling
