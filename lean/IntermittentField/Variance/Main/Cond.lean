module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The conditional variance given an independent variable

If `U` and `T` are independent, `Φ` is bounded and measurable, and the variance of `Φ(U, t)` is at most
`B` for every `t`, then `E (Φ(U, T) - E[Φ(U, t)]|_{t = T})² ≤ B` (`06-genealogy.tex:180`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace IntermittentField

theorem crvar2_integral_sq_sub_le {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] [MeasurableSpace F] {U : Ω → E} {T : Ω → F}
    (hU : AEMeasurable U μ) (hT : AEMeasurable T μ) (hind : IndepFun U T μ) {Φ : E → F → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) {S B : ℝ} (hS : ∀ u t, |Φ u t| ≤ S)
    (hB : ∀ t, variance (fun ω ↦ Φ (U ω) t) μ ≤ B) :
    ∫ ω, (Φ (U ω) (T ω) - ∫ ω', Φ (U ω') (T ω) ∂μ) ^ 2 ∂μ ≤ B := by
  set νU := μ.map U with hνU
  set νT := μ.map T with hνT
  have : IsProbabilityMeasure νU := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  have : IsProbabilityMeasure νT := (Measure.isProbabilityMeasure_map_iff hT).2 inferInstance
  have hjoint : μ.map (fun ω ↦ (U ω, T ω)) = νU.prod νT :=
    (indepFun_iff_map_prod_eq_prod_map_map hU hT).1 hind
  let G : F → ℝ := fun t ↦ ∫ u, Φ u t ∂νU
  have hG : Measurable G := (hΦ.stronglyMeasurable.integral_prod_left (μ := νU)).measurable
  have hGμ (t : F) : ∫ ω', Φ (U ω') t ∂μ = G t :=
    (integral_map (f := fun u ↦ Φ u t) hU hΦ.of_uncurry_right.aestronglyMeasurable).symm
  let H : E × F → ℝ := fun z ↦ (Φ z.1 z.2 - G z.2) ^ 2
  have hH : Measurable H := ((hΦ.sub (hG.comp measurable_snd)).pow_const 2)
  have hbd : ∀ z, |H z| ≤ (S + S) ^ 2 := fun z ↦ by
    have h1 := abs_sub (Φ z.1 z.2) (G z.2)
    have h2 : |G z.2| ≤ S := by
      have := norm_integral_le_of_norm_le_const (μ := νU) (f := fun u ↦ Φ u z.2) (C := S)
        (.of_forall fun u ↦ by simpa using hS u z.2)
      simpa [G] using this
    have h3 : |Φ z.1 z.2 - G z.2| ≤ S + S := by linarith [hS z.1 z.2]
    simp only [H, abs_pow, sq_abs]
    calc (Φ z.1 z.2 - G z.2) ^ 2 = |Φ z.1 z.2 - G z.2| ^ 2 := (sq_abs _).symm
      _ ≤ (S + S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hint : Integrable H (νU.prod νT) :=
    Integrable.of_bound hH.aestronglyMeasurable ((S + S) ^ 2) (.of_forall fun z ↦ by
      simpa using hbd z)
  have hleft : ∫ ω, (Φ (U ω) (T ω) - ∫ ω', Φ (U ω') (T ω) ∂μ) ^ 2 ∂μ = ∫ z, H z ∂(νU.prod νT) := by
    rw [← hjoint, integral_map (hU.prodMk hT) hH.aestronglyMeasurable]
    simp only [H, hGμ]
  rw [hleft, integral_prod_symm _ hint]
  have hinner (t : F) : ∫ u, H (u, t) ∂νU = variance (fun ω ↦ Φ (U ω) t) μ := by
    rw [← Function.comp_def (fun u ↦ Φ u t) U, ← variance_map hΦ.of_uncurry_right.aemeasurable hU,
      variance_eq_integral hΦ.of_uncurry_right.aemeasurable]
  simp only [hinner]
  calc ∫ t, variance (fun ω ↦ Φ (U ω) t) μ ∂νT ≤ ∫ _t, B ∂νT :=
        integral_mono_of_nonneg (.of_forall fun t ↦ variance_nonneg _ _) (integrable_const _)
          (.of_forall hB)
    _ = B := by simp

end IntermittentField
