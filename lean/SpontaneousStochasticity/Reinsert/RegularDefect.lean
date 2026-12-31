module

public import SpontaneousStochasticity.Reinsert.RadialBudgetDefect
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Cellprob.CutoffMoment

/-! # Cutoff defect moments on the common regular sample space -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Section3.Cutoff CoarseObservables Gauge
open scoped ENNReal

/-- The signed cutoff defect of sections/05-contraction.tex:321,331,346
has its order-`p` moment on the regular shell carrier of the centered
correction equations. The law is pulled back from the ABK cutoff sample. -/
theorem reinsertion_regular_cutoff_defect_moments (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, ∀ hg : 0 < γ, γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (k : ℤ) (negative : Bool),
          (k = m + 1 ∨ k = m + 3) →
          let M := cutoffABKModel P hP ν
          let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
          let Q := originCube d k
          let E := fun ω : OmegaReg d γ =>
            let j := if negative then negateOmegaReg ω else ω
            let a := coefficientCutoffCoeffOn M m (cutoffSampleOfOmegaReg hg (translateOmegaReg z j)) Q
            ENNReal.ofReal (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
              (rootPointwiseCoeffFamily Q a) (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ)))
          MemLp E (ENNReal.ofReal p) μ ∧ eLpNorm E (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨γ₀, hg₀, hgsmall, h⟩ := reinsertion_radial_budget_defect_moments d cstar hcstar
  refine ⟨γ₀, hg₀, hgsmall, ?_⟩
  intro p hp
  obtain ⟨C, hC, HC⟩ := h p hp
  refine ⟨C, hC, ?_⟩
  intro γ hg hγ P hP m ν z k negative hk M μ Q E
  let T := if negative then negateCutoffSample ∘ translateCutoffSample z else translateCutoffSample z
  let F := fun j : CutoffSample d =>
    ENNReal.ofReal (HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q (coefficientCutoffCoeffOn M m (T j) Q))
      (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ)))
  have he : E = F ∘ cutoffSampleOfOmegaReg hg := by
    funext j
    have hj : cutoffSampleOfOmegaReg hg
        (translateOmegaReg z (if negative then negateOmegaReg j else j)) =
        T (cutoffSampleOfOmegaReg hg j) := by
      cases negative
      · rfl
      · apply Subtype.ext
        exact Shell.translate_negate z j.1
    dsimp only [E, F, Function.comp_apply]
    rw [hj]
  have hmap := Cellprob.cellprob_cutoffSample_measurePreserving hg P hP ν
  obtain ⟨hF, hFn⟩ := HC γ hg hγ P hP m ν z k negative hk
  rw [he, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hmap]
  exact ⟨hF.comp_measurePreserving hmap, hFn⟩

end SpontaneousStochasticity.Reinsert
