module

public import SpontaneousStochasticity.Reinsert.CutoffDefect
public import SpontaneousStochasticity.Radial.PhysicalComparison
import Algsuperdiff.Section4.Support.FluxCorrectedTwoScaleCarrier

/-!
# The cutoff defect in the radial budget

The comparison uses the root pointwise family constructed from the coefficient
on one cube. The defect moment uses the full cutoff family. Each descendant
response sees the same cutoff coefficient, so the two defects agree.
-/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support MeasureTheory CoarseObservables
open scoped ENNReal

/-- On the parent cube, the root pointwise cutoff defect used by
`radialPhysicalBudget` equals the cutoff-family defect. -/
theorem reinsertion_radial_budget_defect_eq {d : ℕ} [NeZero d] (M : ABKModel d)
    (m : ℤ) (Q : TriadicCube d) (ω : CutoffSample d) (σ : ℝ) :
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (rootPointwiseCoeffFamily Q (coefficientCutoffCoeffOn M m ω Q)) (scalarMatrix σ) =
      HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ) := by
  let a := coefficientCutoffCoeffOn M m ω Q
  let F := rootPointwiseCoeffFamily Q a
  let G := coefficientCutoffTriadicCoeffFamily M m ω
  have hscale (k : ℤ) (hk : k ≤ Q.scale) :
      maxDescendantNormalizedBlockResponseAtScale Q k F (scalarMatrix σ) =
        maxDescendantNormalizedBlockResponseAtScale Q k G (scalarMatrix σ) := by
    refine finsetSupReal_congr _ fun R hR => normalizedBlockResponseMax_congr_of_aeeq R _ ?_
    have h := rootPointwiseCoeffFamily_descendant_aeeq Q a hk hR
    refine h.trans ?_
    exact Filter.EventuallyEq.rfl
  change Book.Ch02.HomogenizationErrorFinite Q Q.scale (1 / 32) .infinity 2 F (scalarMatrix σ) =
    Book.Ch02.HomogenizationErrorFinite Q Q.scale (1 / 32) .infinity 2 G (scalarMatrix σ)
  unfold Book.Ch02.HomogenizationErrorFinite
  refine congrArg (fun x : ℝ => Real.rpow x (1 / 2)) (tsum_congr fun l => ?_)
  have hl : Q.scale - (l : ℤ) ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg l)
  rw [Book.Ch02.scaleResponseAtScale_infinity_rpow_two_eq Q hl,
    Book.Ch02.scaleResponseAtScale_infinity_rpow_two_eq Q hl, hscale _ hl]

/-- The order-p bound for the actual defect factor of the radial budget
on the cubes used in sections/05-contraction.tex:331 and :339. -/
theorem reinsertion_radial_budget_defect_moments (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (k : ℤ) (negative : Bool),
          (k = m + 1 ∨ k = m + 3) →
          let M := cutoffABKModel P hP ν
          let μ := (cutoffSampleLaw M).toMeasure
          let T := if negative then negateCutoffSample ∘ translateCutoffSample z
            else translateCutoffSample z
          let Q := originCube d k
          let E := fun ω => ENNReal.ofReal (HomogenizationErrorOnCube Q (1 / 32)
            .infinity (.finite 2) (rootPointwiseCoeffFamily Q (coefficientCutoffCoeffOn M m (T ω) Q))
            (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ)))
          MemLp E (ENNReal.ofReal p) μ ∧
            eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨γ₀, hg₀, hgsmall, h⟩ := reinsertion_radial_cutoff_defect_moments d cstar hcstar
  refine ⟨γ₀, hg₀, hgsmall, ?_⟩
  intro p hp
  obtain ⟨C, hC, hmom⟩ := h p hp
  refine ⟨C, hC, ?_⟩
  intro γ hg hg₀' P hP m ν z k negative hk M μ T Q E
  let F := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (coefficientCutoffTriadicCoeffFamily M m (T ω)) (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ))
  have hE : E = fun ω => ENNReal.ofReal (F ω) := by
    funext ω
    exact congrArg ENNReal.ofReal (reinsertion_radial_budget_defect_eq M m Q (T ω) _)
  have ⟨hF, hFn⟩ := hmom γ hg hg₀' P hP m ν z k negative hk
  rw [hE]
  have hmeas : AEStronglyMeasurable (fun ω => ENNReal.ofReal (F ω)) μ :=
    hF.aestronglyMeasurable.aemeasurable.ennreal_ofReal.aestronglyMeasurable
  have hn : eLpNorm (fun ω => ENNReal.ofReal (F ω)) (ENNReal.ofReal p) μ ≤
      eLpNorm F (ENNReal.ofReal p) μ := by
    refine eLpNorm_mono_enorm hmeas (fun ω => ?_)
    simp only [enorm_eq_self, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  constructor
  · exact memLp_iff.mpr (hn.trans_lt hF.eLpNorm_lt_top)
  · exact hn.trans hFn

end SpontaneousStochasticity.Reinsert
