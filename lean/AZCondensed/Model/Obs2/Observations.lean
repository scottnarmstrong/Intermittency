module

public import AZCondensed.Model.Obs2.Identity
public import AZCondensed.Model.Obs2.Measurable
public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Model.Obs.Geometry
import AZCondensed.Model.Obs.Moments
import AZCondensed.Model.Obs.Bounds
import AZCondensed.Prelim.Cubes.Geometry

/-! Measurability, cell identity and local bounds for the observations. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Model

/-- Lemma 3.5.
The observations are locally measurable, the cell moment is the moment of
the observation-vector norm, and both scalar observations admit dimensional
oscillation and moment bounds on the observation window. -/
theorem observations (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
        (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
        y ∈ cube z (m - 2) →
        let s := localShellSigma M m (cube z m)
        Measurable[s] (observationVector M n e' none z m y) ∧
        ∀ (_he : vecNorm e' = 1) (r : ℝ)
          (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)),
          Measurable[s.prod inferInstance]
            (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
              observationVector M n e' (some ⟨(r, t.2.val), hr, hr', t.2.property⟩) z m y t.1)) ∧
      (∀ (M : ABKModel d) (n m : ℤ) (z e e' : Vec d) (p : ℝ), IsRotationInvariant M →
        n + 2 ≤ m →
        (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        vecNorm e = 1 → e' ≠ 0 → 1 ≤ p →
        (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2)
          (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p)) ∂M.P.toMeasure) =
          ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      ∀ (n m : ℤ) (z y e' υ : Vec d) (r : ℝ),
        n + 2 ≤ m →
        (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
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
          Measurable (fun t : Ω × cube z m ↦ (u t.1).toFun t.2.val) →
          ∀ q : ℝ, 1 ≤ q →
            max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad))
              (ENNReal.ofReal q) μ)
              (eLpNorm (fun ω ↦ (u ω).toFun (y + (3 : ℝ) ^ n • υ + r • e') -
                (u ω).toFun (y + (3 : ℝ) ^ n • υ)) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
              ⨆ x : K, eLpNorm (fun ω ↦ (u ω).toFun x) (ENNReal.ofReal q) μ := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨C₁, hC₁, hosc⟩ := observation_le_oscillation d
    obtain ⟨C₂, _, hmom⟩ := observation_eLpNorm_le d
    refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), observationVectors_measurable,
      cell_observation_moment_eq, ?_⟩
    intro n m z y e' υ r hm hz hy hyz he hr hr' hυ K
    have hgeo := observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
    refine ⟨hgeo.1, ?_, ?_⟩
    · intro u hu
      refine (hosc n m z y e' υ r hm hz hy hyz he hr hr' hυ u hu).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) Metric.diam_nonneg
    · intro Ω _ μ _ u hu hU q hq
      classical
      let U := cube z m
      have hB : MeasurableSet U := (cube_isDomain z m).1.measurableSet
      let v (ω : Ω) : H1Function U :=
        { u ω with
          toFun := U.indicator (u ω).toFun
          memL2 := (memLp_congr_ae ((ae_restrict_mem hB).mono fun _ hx ↦
            Set.indicator_of_mem hx _)).2 (u ω).memL2
          hasWeakGradient := fun i φ hφ hc hs ↦
            (setIntegral_congr_fun hB fun x hx ↦ by rw [Set.indicator_of_mem hx]).trans
              ((u ω).hasWeakGradient i φ hφ hc hs) }
      have hv : ∀ ω, ContinuousOn (v ω).toFun U := fun ω ↦
        (hu ω).congr fun _ hx ↦ Set.indicator_of_mem hx _
      have hV : Measurable (fun t : Ω × Vec (d + 1) ↦ (v t.1).toFun t.2) := by
        have hdom : MeasurableSet {t : Ω × Vec (d + 1) | t.2 ∈ U} := measurable_snd hB
        have hrestrict : Measurable (fun t : {t : Ω × Vec (d + 1) | t.2 ∈ U} ↦
            (u t.val.1).toFun t.val.2) :=
          hU.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk (h := fun t ↦ t.property)))
        simpa only [v, Set.indicator, Set.mem_ofPred_eq, dite_eq_ite] using
          hrestrict.dite (g := fun _ ↦ (0 : ℝ)) measurable_const hdom
      have hsub : cube z (m - 1) ⊆ U := by
        rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hK : K ⊆ U := hgeo.1.trans hsub
      have hbound := hmom n m z y e' υ r hm hz hy hyz he hr hr' hυ μ v hv hV q hq
      simp only [v, Set.indicator_of_mem (hK hgeo.2.2.1), Set.indicator_of_mem (hK hgeo.2.2.2),
        Set.indicator_of_mem (hK (Subtype.property _))] at hbound
      exact hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _)

end AZCondensed.Model
