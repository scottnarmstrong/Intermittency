module

public import AZCondensed.Model.Obs.Geometry
public import AZCondensed.Model.Obs.Identity
public import AZCondensed.Model.Obs.Measurable
public import AZCondensed.Model.Obs.Moments

/-! # The observations lemma. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Model

/-- Lemma 3.5.
The observations are locally measurable, the cell moment is the moment of
the observation-vector norm, and both scalar observations admit the dimensional
oscillation and moment bounds on the observation window. -/
theorem observations_of_inputs (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel (d + 1))
        (_l_meas_joint_fields : ∀ (z : Vec (d + 1)) (m : ℤ),
          let s := (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
            (fun ω : ℤ → ShellField (d + 1) ↦ ω k x) inferInstance)
            ⊔ MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
          haveI := neZero_of_model M
          ∀ ξ : Vec (d + 1), @StronglyMeasurable _ _ _ s (fun ω : ℤ → ShellField (d + 1) ↦
            solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
              (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0)),
        ∀ (n m : ℤ) (z y e' : Vec (d + 1)), n + 2 ≤ m →
        (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
        y ∈ cube z (m - 2) →
        let s := (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
          (fun ω : ℤ → ShellField (d + 1) ↦ ω k x) inferInstance)
          ⊔ MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
        Measurable[s] (observationVector M n e' none z m y) ∧
        ∀ (_he : vecNorm e' = 1) (r : ℝ)
          (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)),
          Measurable[s.prod inferInstance]
            (fun t : (ℤ → ShellField (d + 1)) × cube (0 : Vec (d + 1)) 0 ↦
              observationVector M n e' (some ⟨(r, t.2.val), hr, hr', t.2.property⟩) z m y t.1)) ∧
      (∀ (M : ABKModel (d + 1))
        (_e_inc_vector : ∀ (n m : ℤ) (z y e' ξ : Vec (d + 1)) (_hm : n + 2 ≤ m)
          (_hz : ∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
          (_hy : ∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
          (_hyz : y ∈ cube z (m - 2)) (obs : Observation (d + 1) n)
          (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField (d + 1)),
          vecDot (observationVector M n e' obs z m y ω) ξ =
            observationValue n e' obs y
              (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)) (harmonicCubeGrad M z m ω ξ)),
        ∀ (n m : ℤ) (z e e' : Vec (d + 1)) (p : ℝ), IsRotationInvariant M →
        n + 2 ≤ m →
        (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        vecNorm e = 1 → e' ≠ 0 → 1 ≤ p →
        (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2)
          (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p)) ∂M.P.toMeasure) =
          ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      ∀ (n m : ℤ) (z y e' υ : Vec (d + 1)) (r : ℝ),
        n + 2 ≤ m →
        (∃ k : Fin (d + 1) → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin (d + 1) → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
        y ∈ cube z (m - 2) → vecNorm e' = 1 →
        (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) → υ ∈ cube 0 0 →
        let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
        K ⊆ cube z (m - 1) ∧
        (∀ (u : H1Function (cube z m)), ContinuousOn u.toFun (cube z m) →
          max |vecDot e' (volumeAverageVec (cube y n) u.grad)|
            (|u.toFun (y + (3 : ℝ) ^ n • υ + r • e') - u.toFun (y + (3 : ℝ) ^ n • υ)| / r) ≤
          C * (3 : ℝ) ^ (-n) * Metric.diam (u.toFun '' K)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (u : Ω → H1Function (cube z m)),
          (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
          Measurable (fun t : Ω × Vec (d + 1) ↦ (u t.1).toFun t.2) →
          ∀ q : ℝ, 1 ≤ q →
            max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad))
              (ENNReal.ofReal q) μ)
              (eLpNorm (fun ω ↦ (u ω).toFun (y + (3 : ℝ) ^ n • υ + r • e') -
                (u ω).toFun (y + (3 : ℝ) ^ n • υ)) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
              ⨆ x : K, eLpNorm (fun ω ↦ (u ω).toFun x) (ENNReal.ofReal q) μ := by
  obtain ⟨C₁, hC₁, hosc⟩ := observation_le_oscillation d
  obtain ⟨C₂, hC₂, hmom⟩ := observation_eLpNorm_le d
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), observationVectors_measurable_of_inputs,
    cell_observation_moment_eq_of_inputs, ?_⟩
  intro n m z y e' υ r hm hz hy hyz he hr hr' hυ K
  refine ⟨(observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ).1, ?_, ?_⟩
  · intro u hu
    refine (hosc n m z y e' υ r hm hz hy hyz he hr hr' hυ u hu).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) Metric.diam_nonneg
  · intro Ω _ μ _ u hu hU q hq
    refine (hmom n m z y e' υ r hm hz hy hyz he hr hr' hυ μ u hu hU q hq).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _

end AZCondensed.Model
