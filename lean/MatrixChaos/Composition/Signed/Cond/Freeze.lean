module

public import MatrixChaos.Composition.Signed.Cond.Moments
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Signed.Cond.Fubini
import MatrixChaos.Composition.Signed.Cond.Ibp
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Composition.Signed.Cond.Tail
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Conditional expectation given `𝓕_s` of a pairing with `φ_{s,t}`

`sections/07-pf-composition.tex:28`: since `Y_s` is `𝓕_s`-measurable and `φ_{s,t}(y)` is independent
of `𝓕_s` with the law `y + σ_t Z`, Fubini's theorem gives
`E[∫ Y_s(y)_j h(φ_{s,t}(y)) dy | 𝓕_s] = ∫ Y_s(y)_j (𝖯_{σ_t} h)(y) dy`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Freezing in `𝓕_s`** for the `j`-th coordinate of `Y_s` against a bounded continuous
continuous test `h` with compact support. -/
theorem condExp_integral_compInvFlow_mul (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) {s t : ℝ≥0}
    (hst : s ≤ t) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (j : Fin d) :
    Integrable (fun ω => ∫ y, compInvFlow φ 0 s ω y j * h (φ s t ω y)) P ∧
      (∀ᵐ ω ∂P, Integrable (fun y => compInvFlow φ 0 s ω y j * h (φ s t ω y))) ∧
      P[fun ω => ∫ y, compInvFlow φ 0 s ω y j * h (φ s t ω y) | compSigma P W 0 s] =ᵐ[P]
        fun ω => ∫ y, compInvFlow φ 0 s ω y j *
          ∫ z, h (y + condSigma Q γ s t • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨B, R, hB, hR⟩ := exists_bound_of_hasCompactSupport hc hs
  obtain ⟨a, ha, hY⟩ := exists_integral_norm_compInvFlow_le hd hQ hW hγ hφ s
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_gaussian_le hc hB hR (σ' := condSigma Q γ s t)
  have h𝒢 := backFlow_compSigma_le hW 0 s
  have hUm := measurable_prod_compInvFlow hd hQ hW hφ continuous_const s
  have hU : Measurable[(compSigma P W 0 s).prod inferInstance]
      (Function.uncurry fun ω y => compInvFlow φ 0 s ω y j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp hUm
  have hVm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => h (φ s t p.1 p.2)) :=
    hc.measurable.comp (measurable_prod_compFlow hφ hst)
  have hU' : Measurable (Function.uncurry fun ω y => compInvFlow φ 0 s ω y j) :=
    hU.mono (sup_le_sup (MeasurableSpace.comap_mono h𝒢) le_rfl) le_rfl
  have hUi (y) : Integrable (fun ω => compInvFlow φ 0 s ω y j) P := by
    refine (hY y).1.mono' (hU'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    exact PiLp.norm_apply_le _ _
  have hVi (y) : Integrable (fun ω => h (φ s t ω y)) P :=
    Integrable.of_bound (hVm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _)
  have key := condExp_integral_mul_of_indep (U := fun ω y => compInvFlow φ 0 s ω y j)
    (V := fun ω y => h (φ s t ω y)) (μ := volume) hVm h𝒢 hU
    (fun y => indep_comp_compFlow hd hQ hW hφ hst y hc.measurable) hUi hVi ?_
  · refine ⟨key.1, key.2.1, key.2.2.trans (ae_of_all _ fun ω => ?_)⟩
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [integral_comp_compFlow hd hQ hW hγ hφ hst y hc.measurable]
  · have hC0 : 0 ≤ C := by
      have := hC (condSigma Q γ s t) (Real.sqrt_nonneg _) le_rfl 0
      have h0 : 0 ≤ ∫ z, ‖h (0 + condSigma Q γ s t • z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        integral_nonneg fun _ => norm_nonneg _
      simpa using h0.trans this
    have hUn : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin d) =>
        ∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P :=
      (show Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => ‖compInvFlow φ 0 s p.1 p.2 j‖) from
        hU'.norm).stronglyMeasurable.integral_prod_left' (μ := P)
    have hVn : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin d) =>
        ∫ ω, ‖h (φ s t ω y)‖ ∂P :=
      (show Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => ‖h (φ s t p.1 p.2)‖) from
        hVm.norm).stronglyMeasurable.integral_prod_left' (μ := P)
    refine integrable_of_norm_le_tail (a := a) (hUn.mul hVn).aestronglyMeasurable hC0 fun y => ?_
    have h1 : ∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P ≤ a + ‖y‖ :=
      (integral_mono (hUi y).norm (hY y).1 fun ω => PiLp.norm_apply_le _ _).trans (hY y).2
    have h2 : ∫ ω, ‖h (φ s t ω y)‖ ∂P ≤ C * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
      rw [integral_comp_compFlow hd hQ hW hγ hφ hst y (h := fun x => ‖h x‖) hc.measurable.norm]
      exact hC _ (Real.sqrt_nonneg _) le_rfl y
    have h3 : 0 ≤ ∫ ω, ‖compInvFlow φ 0 s ω y j‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    have h4 : 0 ≤ ∫ ω, ‖h (φ s t ω y)‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    simp only [Real.norm_of_nonneg (mul_nonneg h3 h4)]
    calc _ ≤ (a + ‖y‖) * (C * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) := mul_le_mul h1 h2 h4 (by positivity)
      _ = _ := by ring

end MatrixChaos
