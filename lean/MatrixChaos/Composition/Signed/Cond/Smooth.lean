module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
import MatrixChaos.Composition.Signed.Cond.Tail
import Mathlib.MeasureTheory.Integral.Prod

/-! # Absolute convergence of `∬ h(y + σz) U(y) dy dz`

`sections/07-pf-composition.tex:28` (last sentence): the double integrals converge absolutely almost surely
when `E|U(y)| ≲ 1 + |y|` and `h` is bounded with compact support, by the tail bound `(e.pf.comp.tail)` and
Tonelli's theorem.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost surely `(y, z) ↦ h(y + σz) U(y)` is integrable for Lebesgue times the Gaussian. -/
theorem ae_integrable_prod_gaussSmooth {U : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Measurable (Function.uncurry U)) (hUi : ∀ y, Integrable (fun ω => U ω y) P) {a : ℝ}
    (hUb : ∀ y, ∫ ω, ‖U ω y‖ ∂P ≤ a + ‖y‖) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous h) {B R σ' : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hR : ∀ x, R < ‖x‖ → h x = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσσ' : σ ≤ σ') :
    ∀ᵐ ω ∂P, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      h (p.1 + σ • p.2) * U ω p.1) (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  set γ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_gaussian_le hc hB hR (σ' := σ')
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl (hσ.trans hσσ') 0
    have h0 : 0 ≤ ∫ z, ‖h (0 + (0 : ℝ) • z)‖ ∂γ₀ := integral_nonneg fun _ => norm_nonneg _
    simpa using h0.trans this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm : Measurable (fun p : Ω × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      h (p.2.1 + σ • p.2.2) * U p.1 p.2.1) :=
    (hc.measurable.comp (measurable_snd.fst.add (measurable_snd.snd.const_smul σ))).mul
      (hU.comp (measurable_fst.prodMk measurable_snd.fst))
  have hI : Integrable (fun p : Ω × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      h (p.2.1 + σ • p.2.2) * U p.1 p.2.1) (P.prod (volume.prod γ₀)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun p => (hUi p.1).const_mul (h (p.1 + σ • p.2)), ?_⟩
    have hn : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ ω, ‖h (p.1 + σ • p.2) * U ω p.1‖ ∂P = ‖h (p.1 + σ • p.2)‖ * ∫ ω, ‖U ω p.1‖ ∂P := by
      intro p; simp only [norm_mul]; exact integral_const_mul _ _
    simp only [hn]
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖h (p.1 + σ • p.2)‖ * ∫ ω, ‖U ω p.1‖ ∂P) := by
      have hu : Measurable fun y : EuclideanSpace ℝ (Fin d) => ∫ ω, ‖U ω y‖ ∂P :=
        (show Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => ‖U p.1 p.2‖) from
          hU.norm).stronglyMeasurable.integral_prod_left' (μ := P) |>.measurable
      exact (hc.measurable.comp (measurable_fst.add (measurable_snd.const_smul σ))).norm.mul
        (hu.comp measurable_fst)
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
    · refine Integrable.of_bound (C := B * (a + ‖y‖)) ?_ (ae_of_all _ fun z => ?_)
      · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · simp only [norm_mul, norm_norm]
        have h1 : 0 ≤ ∫ ω, ‖U ω y‖ ∂P := integral_nonneg fun _ => norm_nonneg _
        rw [Real.norm_of_nonneg h1]
        exact mul_le_mul (hB _) (hUb y) h1 hB0
    · refine integrable_of_norm_le_tail (a := a) (C := C) (
        hmeas.norm.stronglyMeasurable.integral_prod_right' (ν := γ₀) |>.aestronglyMeasurable) hC0 fun y => ?_
      have h1 : 0 ≤ ∫ ω, ‖U ω y‖ ∂P := integral_nonneg fun _ => norm_nonneg _
      have h2 : ‖∫ z, ‖‖h (y + σ • z)‖ * ∫ ω, ‖U ω y‖ ∂P‖ ∂γ₀‖ ≤
          (C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) * ∫ ω, ‖U ω y‖ ∂P := by
        simp only [norm_mul, norm_norm, Real.norm_of_nonneg h1]
        rw [integral_mul_const, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) h1)]
        exact mul_le_mul_of_nonneg_right (hC σ hσ hσσ' y) h1
      refine h2.trans ?_
      calc _ ≤ (C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) * (a + ‖y‖) :=
            mul_le_mul_of_nonneg_left (hUb y) (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _))
        _ = _ := by ring
  exact hI.prod_right_ae

end MatrixChaos
