module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Common.FieldLaw.Freezing
import Mathlib.MeasureTheory.Integral.Prod

/-! # The transition semigroup of the transposed column

Restart of the right Euler limit and independence from the augmented driver filtration give
the conditional transition formula for bounded measurable functions. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The transition expectation of the column process started at `y`. -/
@[expose] noncomputable def angularTransition
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (s : ℝ≥0)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∫ ω, g ((brownianSL hG s ω)ᵀ *ᵥ y) ∂P

private theorem angularDynkin_measurable_action :
    Measurable (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ => p.2ᵀ *ᵥ p.1) :=
  (continuous_snd.matrix_transpose.matrix_mulVec continuous_fst).measurable

/-- Borel measurability in the starting column. -/
theorem measurable_angularTransition
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (s : ℝ≥0)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (angularTransition hG s g) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm : Measurable (fun p : (Fin d → ℝ) × Ω => g ((brownianSL hG s p.2)ᵀ *ᵥ p.1)) :=
    hg.comp (angularDynkin_measurable_action.comp
      (measurable_fst.prodMk ((brownianSL hG s).measurable.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Conditional transition of the transposed column in the augmented driver filtration. -/
theorem condExp_angularTransition (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s t : ℝ≥0) (ξ : Fin d → ℝ) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    P[fun ω => g ((brownianSL hG (t + s) ω)ᵀ *ᵥ ξ) |
        augmentedFiltration P G hG.measurable t] =ᵐ[P]
      fun ω => angularTransition hG s g ((brownianSL hG t ω)ᵀ *ᵥ ξ) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let Y : Ω → Fin d → ℝ := fun ω => (brownianSL hG t ω)ᵀ *ᵥ ξ
  let W := brownianSL (hG.shift t) s
  let f : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ → ℝ := fun p => g (p.2ᵀ *ᵥ p.1)
  have hf : Measurable f := hg.comp angularDynkin_measurable_action
  have hY : Measurable[augmentedFiltration P G hG.measurable t] Y :=
    angularDynkin_measurable_action.comp
      (measurable_const.prodMk (measurable_brownianSL_augmentedFiltration hG t))
  have hW : Measurable W := W.measurable
  have hi : Integrable (fun ω => f (Y ω, W ω)) P :=
    (integrable_const C).mono'
      (hf.comp ((hY.mono (Filtration.le _ _) le_rfl).prodMk hW)).aestronglyMeasurable
      (ae_of_all _ fun ω => hC ((W ω)ᵀ *ᵥ Y ω))
  obtain ⟨hrestart, hind⟩ := brownianSL_restart hd hG s t
  have heq : (fun ω => g ((brownianSL hG (t + s) ω)ᵀ *ᵥ ξ)) =ᵐ[P]
      fun ω => f (Y ω, W ω) := by
    filter_upwards [hrestart] with ω hω
    simp only [f, Y, W, hω, transpose_mul, mulVec_mulVec]
  have hfreeze := condExp_comp_indep_eq (Filtration.le _ _) hY hW
    (indep_of_indep_of_le_left hind (le_iSup (fun u => MeasurableSpace.comap (brownianSL (hG.shift t) u) inferInstance) s)) hf hi
  refine (condExp_congr_ae heq).trans (hfreeze.trans (ae_of_all _ fun ω => ?_))
  have hlaw : IdentDistrib W (brownianSL hG s) P P :=
    ((hG.shift t).identDistrib_brownianSL_fdd hG (fun _ : Fin 1 => s)).comp
      (measurable_pi_apply 0)
  exact (hlaw.comp (hf.comp (measurable_const.prodMk measurable_id))).integral_eq

/-- Semigroup composition, in the order of the column process. -/
theorem angularTransition_add (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s t : ℝ≥0) (ξ : Fin d → ℝ) {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    angularTransition hG (t + s) g ξ =
      angularTransition hG t (angularTransition hG s g) ξ := by
  rw [angularTransition, ← integral_condExp (Filtration.le
    (augmentedFiltration P G hG.measurable) t)]
  exact integral_congr_ae (condExp_angularTransition hd hG s t ξ hg hC)

end MatrixChaos
