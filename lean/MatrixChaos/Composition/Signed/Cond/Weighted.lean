module

public import MatrixChaos.Composition.Signed.Cond.Moments
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Composition.Signed.Cond.Tail
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrals of `Y_s` against a decaying weight

`sections/07-pf-composition.tex:28`: for a weight `D` with `|D(y)| ≲ (1+|y|)^{-(d+2)}`, the random variable
`∫ Y_s(y)_j D(y) dy` is almost surely absolutely convergent, and its `L¹(P)` norm is at most
`∫ |D(y)| E|Y_s(y)| dy` (Tonelli's theorem).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Joint measurability of the integrand `Y_s(ω, y)_j D(y)`. -/
theorem measurable_prod_compInvFlow_mul (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0) (j : Fin d)
    {D : EuclideanSpace ℝ (Fin d) → ℝ} (hD : Measurable D) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => compInvFlow φ 0 s p.1 p.2 j * D p.2) := by
  have h := ((EuclideanSpace.proj j).continuous.measurable.comp
    (measurable_prod_compInvFlow hd hQ hW hφ (continuous_const (y := γ)) s))
  exact (h.mono (sup_le_sup (MeasurableSpace.comap_mono (backFlow_compSigma_le hW 0 s)) le_rfl)
    le_rfl).mul (hD.comp measurable_snd)

/-- For a decaying weight `D`, `∫ Y_s(y)_j D(y) dy` is almost surely absolutely convergent. -/
theorem ae_integrable_compInvFlow_mul (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0)
    (j : Fin d) {D : EuclideanSpace ℝ (Fin d) → ℝ} (hD : Measurable D) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y, ‖D y‖ ≤ C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) :
    ∀ᵐ ω ∂P, Integrable (fun y => compInvFlow φ 0 s ω y j * D y) := by
  obtain ⟨a, ha, hY⟩ := exists_integral_norm_compInvFlow_le hd hQ hW hγ hφ s
  have hm := measurable_prod_compInvFlow_mul hd hQ hW hφ s j hD
  have hI : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) => compInvFlow φ 0 s p.1 p.2 j * D p.2)
      (P.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => (integrable_compInvFlow_apply hd hQ hW hγ hφ s y j).mul_const (D y), ?_⟩
    refine integrable_of_norm_le_tail (a := a) (C := C)
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable hC fun y => ?_
    have h1 : ∫ ω, ‖compInvFlow φ 0 s ω y j * D y‖ ∂P = (∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P) * ‖D y‖ := by
      simp only [norm_mul]; exact integral_mul_const _ _
    have h2 : ∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P ≤ a + ‖y‖ :=
      (integral_mono (integrable_compInvFlow_apply hd hQ hW hγ hφ s y j).norm (hY y).1
        fun ω => PiLp.norm_apply_le _ _).trans (hY y).2
    simp only [h1, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ (a + ‖y‖) * (C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) :=
          mul_le_mul h2 (hle y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact hI.prod_right_ae

/-- `‖∫ Y_s(y)_j D(y) dy‖_{L¹(P)} ≤ ∫ |D(y)| (a + |y|) dy`, with `a` independent of `D`. -/
theorem exists_eLpNorm_integral_compInvFlow_mul_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0)
    (j : Fin d) : ∃ a : ℝ, 0 ≤ a ∧ ∀ {D : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable D →
      eLpNorm (fun ω => ∫ y, compInvFlow φ 0 s ω y j * D y) 1 P ≤
        ∫⁻ y, ENNReal.ofReal (‖D y‖ * (a + ‖y‖)) := by
  obtain ⟨a, ha, hY⟩ := exists_integral_norm_compInvFlow_le hd hQ hW hγ hφ s
  refine ⟨a, ha, fun {D} hD => ?_⟩
  have hm := measurable_prod_compInvFlow_mul hd hQ hW hφ s j hD
  rw [eLpNorm_one_eq_lintegral_enorm
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable]
  calc ∫⁻ ω, ‖∫ y, compInvFlow φ 0 s ω y j * D y‖ₑ ∂P
      ≤ ∫⁻ ω, ∫⁻ y, ‖compInvFlow φ 0 s ω y j * D y‖ₑ ∂volume ∂P :=
        lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ∫⁻ ω, ‖compInvFlow φ 0 s ω y j * D y‖ₑ ∂P ∂volume :=
        lintegral_lintegral_swap hm.enorm.aemeasurable
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        have hYi := (integrable_compInvFlow_apply hd hQ hW hγ hφ s y j)
        have h1 : ∫⁻ ω, ‖compInvFlow φ 0 s ω y j * D y‖ₑ ∂P =
            ENNReal.ofReal (∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P) * ‖D y‖ₑ := by
          simp only [enorm_mul]
          rw [lintegral_mul_const' _ _ enorm_ne_top, ofReal_integral_norm_eq_lintegral_enorm hYi]
        rw [h1, ← ofReal_norm (D y), ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
          mul_comm ‖D y‖]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (integral_mono hYi.norm (hY y).1 fun ω => PiLp.norm_apply_le _ _).trans (hY y).2

end MatrixChaos
