module

public import Algsuperdiff.Section5.Support.LocalizedLocality
import Algsuperdiff.Section5.Support.DatumIntegralContinuity
import Algsuperdiff.Section5.Support.SolutionMeasurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countably many normalized loads determine the local comparison

The localized tests are lower semicontinuous in the coefficient for each
fixed load. A countable subcover of the open failure set selects the loads
needed at the specified two thresholds.
-/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory Set TopologicalSpace
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ}

private theorem localexit_continuous_solutionAverage (M : ABKModel d) (y : Vec d)
    {g : Vec d → Vec d} (hg : NormalizedForceAt y 0 g)
    {p : Vec d} {r : ℝ} (hb : Metric.ball p r ⊆ cubeSetAt y 0) :
    Continuous fun A : ellipticCube M.nu y 0 =>
      ⨍ x in Metric.ball p r, (solutionOfField M y 0 (rpow_three_neg_half_nonneg 0) hg A).toFun x
        ∂volume := by
  simp only [setAverage_eq, smul_eq_mul]
  exact continuous_const.mul (continuous_fieldSetIntegral M y 0
    (rpow_three_neg_half_nonneg 0) hg hb)

/-- Fixed-load comparison test, evaluated by ball averages of the difference
between the solution and the constant-coefficient comparator. -/
@[expose] noncomputable def localexitErrorTest (M : ABKModel d) (y : Vec d) (D : Set (Vec d))
    (g : {g : Vec d → Vec d // NormalizedForceAt y 0 g}) (A : ellipticCube M.nu y 0) : ℝ≥0∞ :=
  ⨆ v : H1Function (cubeSetAt y 0),
    ⨆ _ : IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M 0 : ℝ) • (1 : Mat d)) y 0 v g.1,
      ENNReal.ofReal ((Annealed.sigmaBar M 0 : ℝ) * Real.rpow 3 (-((0 : ℤ) : ℝ))) *
        ballAverageSupNormOn (cubeSetAt y 0) D
          (fun x => (solutionOfField M y 0 (rpow_three_neg_half_nonneg 0) g.2 A).toFun x -
            v.toFun x)

/-- Fixed-load half-Hölder test of the solution. -/
@[expose] noncomputable def localexitRegularityTest (M : ABKModel d) (y : Vec d) (D : Set (Vec d))
    (g : {g : Vec d → Vec d // NormalizedForceAt y 0 g}) (A : ellipticCube M.nu y 0) : ℝ≥0∞ :=
  ENNReal.ofReal ((Annealed.sigmaBar M 0 : ℝ) * Real.rpow 3 (-((0 : ℤ) : ℝ) / 2)) *
    ballAverageHolderOn (cubeSetAt y 0) D
      (solutionOfField M y 0 (rpow_three_neg_half_nonneg 0) g.2 A).toFun

private theorem localexitErrorTest_lsc (M : ABKModel d) (y : Vec d) (D : Set (Vec d))
    (g : {g : Vec d → Vec d // NormalizedForceAt y 0 g}) :
    LowerSemicontinuous (localexitErrorTest M y D g) := by
  unfold localexitErrorTest
  refine lowerSemicontinuous_biSup fun v _ => ?_
  simp only [ballAverageSupNormOn, ENNReal.mul_iSup]
  refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_iSup fun k => ?_
  by_cases hb : Metric.ball x (1 / (k + 1 : ℝ)) ⊆ cubeSetAt y 0
  · simp only [iSup_pos hb]
    have hsub (A : ellipticCube M.nu y 0) :=
      setAverage_ball_sub_of_h1 (solutionOfField M y 0 (rpow_three_neg_half_nonneg 0) g.2 A) v hb
    simp_rw [hsub]
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_ofReal.comp (((localexit_continuous_solutionAverage M y g.2 hb).sub
        continuous_const).abs))).lowerSemicontinuous
  · simp only [iSup_neg hb]
    exact lowerSemicontinuous_const

private theorem localexitRegularityTest_lsc (M : ABKModel d) (y : Vec d) (D : Set (Vec d))
    (g : {g : Vec d → Vec d // NormalizedForceAt y 0 g}) :
    LowerSemicontinuous (localexitRegularityTest M y D g) := by
  unfold localexitRegularityTest
  simp only [ballAverageHolderOn, ENNReal.mul_iSup]
  refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_biSup fun z _ => ?_
  refine lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun k => ?_
  by_cases hx : Metric.ball x (1 / (k + 1 : ℝ)) ⊆ cubeSetAt y 0
  · by_cases hz : Metric.ball z (1 / (k + 1 : ℝ)) ⊆ cubeSetAt y 0
    · simp only [iSup_pos hx, iSup_pos hz]
      exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_ofReal.comp
          (((localexit_continuous_solutionAverage M y g.2 hx).sub
            (localexit_continuous_solutionAverage M y g.2 hz)).abs.div_const _))).lowerSemicontinuous
    · simp only [iSup_pos hx, iSup_neg hz]
      exact lowerSemicontinuous_const
  · simp only [iSup_neg hx]
    exact lowerSemicontinuous_const

private theorem localexit_countable_tests {X I : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : I → X → ℝ≥0∞) (hf : ∀ i, LowerSemicontinuous (F i))
    (a : ℝ≥0∞) :
    ∃ T : Set I, T.Countable ∧ ∀ x, (⨆ i, F i x) ≤ a ↔ ∀ i ∈ T, F i x ≤ a := by
  obtain ⟨T, hT, he⟩ := isOpen_iUnion_countable (fun i => {x | a < F i x})
    (fun i => (hf i).isOpen_preimage a)
  refine ⟨T, hT, fun x => ⟨fun h i _ => le_iSup (fun i => F i x) i |>.trans h, ?_⟩⟩
  intro h
  apply iSup_le
  intro i
  by_contra! hi
  have hx : x ∈ ⋃ i, {x | a < F i x} := mem_iUnion.mpr ⟨i, hi⟩
  rw [← he] at hx
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx
  exact (not_lt_of_ge (h j hj)) hjx

/-- At fixed thresholds, the two full comparison tests are equivalent to
testing one countable family of normalized loads. The family is common to
all continuous coefficients with symmetric part (
u I) on the cube. -/
theorem localexit_countableComparisonTests (M : ABKModel d) (y : Vec d) (Creg eps : ℝ) :
    ∃ D : Set (Vec d), D.Countable ∧ Dense D ∧
      ∃ T : Set {g : Vec d → Vec d // NormalizedForceAt y 0 g}, T.Countable ∧
        ∀ A : ellipticCube M.nu y 0,
          (fieldLocalizedError M 0 y A ≤ ENNReal.ofReal eps ∧
            fieldLocalizedRegularity M 0 y A ≤ ENNReal.ofReal (2 * Creg)) ↔
          ∀ g ∈ T, localexitErrorTest M y D g A ≤ ENNReal.ofReal eps ∧
            localexitRegularityTest M y D g A ≤ ENNReal.ofReal (2 * Creg) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  obtain ⟨E, hE, htestE⟩ := localexit_countable_tests (localexitErrorTest M y D)
    (localexitErrorTest_lsc M y D) (ENNReal.ofReal eps)
  obtain ⟨R, hR, htestR⟩ := localexit_countable_tests (localexitRegularityTest M y D)
    (localexitRegularityTest_lsc M y D) (ENNReal.ofReal (2 * Creg))
  refine ⟨D, hDc, hD, E ∪ R, hE.union hR, fun A => ?_⟩
  rw [fieldLocalizedError_eq_iSup M 0 y hD, fieldLocalizedRegularity_eq_iSup M 0 y hD]
  simp only [iSup_le_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ g _
    exact ⟨iSup_le fun v => iSup_le fun hv => h₁ g.1 g.2 v hv, h₂ g.1 g.2⟩
  · intro h
    have h₁ := (htestE A).mpr fun g hg => (h g (Or.inl hg)).1
    have h₂ := (htestR A).mpr fun g hg => (h g (Or.inr hg)).2
    refine ⟨?_, fun g hg => (iSup_le_iff.mp h₂) ⟨g, hg⟩⟩
    intro g hg v hv
    have hh := (iSup_le_iff.mp h₁) ⟨g, hg⟩
    unfold localexitErrorTest at hh
    exact (iSup_le_iff.mp ((iSup_le_iff.mp hh) v)) hv

end SpontaneousStochasticity.Localexit
