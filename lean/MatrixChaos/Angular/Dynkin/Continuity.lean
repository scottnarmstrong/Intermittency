module

public import MatrixChaos.Angular.Dynkin.Markov
public import MatrixChaos.Frozen.Defs.angularGenerator
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Continuity of the generator and of transition expectations -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The angular generator takes a compactly supported `C²` test to a compactly supported
continuous function. -/
theorem continuous_hasCompactSupport_angularGenerator
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    Continuous (angularGenerator g) ∧ HasCompactSupport (angularGenerator g) := by
  have hgrad : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hH : Continuous (fderiv ℝ (fderiv ℝ g)) := hgrad.continuous_fderiv one_ne_zero
  have hsupport : Function.support (angularGenerator g) ⊆ tsupport g := by
    intro y
    contrapose!
    intro hy
    have hz : fderiv ℝ (fderiv ℝ g) y = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hy' => hy (tsupport_fderiv_subset ℝ hy'))
    simp only [Function.notMem_support, angularGenerator, hz, _root_.zero_apply,
      Finset.sum_const_zero, mul_zero, sub_zero, zero_div]
  refine ⟨?_, hc.mono' hsupport⟩
  unfold angularGenerator dotProduct
  fun_prop

/-- For bounded continuous tests the time and space variables are jointly continuous. -/
theorem continuous_angularTransition
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Continuous (fun p : ℝ≥0 × (Fin d → ℝ) => angularTransition hG p.1 g p.2) := by
  obtain ⟨Y, hYm, hYc, hY⟩ := exists_isContinuousVersion_brownianSL hG
  let f (p : ℝ≥0 × (Fin d → ℝ)) (ω : Ω) := g ((Y p.1 ω)ᵀ *ᵥ p.2)
  have heq : (fun p : ℝ≥0 × (Fin d → ℝ) => angularTransition hG p.1 g p.2) =
      fun p => ∫ ω, f p ω ∂P := by
    funext p
    refine integral_congr_ae ((hY p.1).symm.mono fun ω hω => ?_)
    exact
      congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => g (Aᵀ *ᵥ p.2)) hω
  rw [heq]
  refine continuous_of_dominated (bound := fun _ => C) (fun p => ?_)
    (fun p => ae_of_all _ fun ω => hC _) (integrable_const C) (ae_of_all _ fun ω => ?_)
  · let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    exact (((hg.comp (continuous_id.matrix_transpose.matrix_mulVec continuous_const)).measurable).comp
      (hYm p.1)).aestronglyMeasurable
  · exact hg.comp (((hYc ω).comp continuous_fst).matrix_transpose.matrix_mulVec continuous_snd)

end MatrixChaos
