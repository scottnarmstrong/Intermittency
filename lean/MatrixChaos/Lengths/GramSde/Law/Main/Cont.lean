module

public import MatrixChaos.Lengths.GramSde.Chain.Step
import MatrixChaos.Frozen.exists_isContinuousVersion_leftBrownian
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # `t ↦ P_t` is continuous in probability

`sections/06-pf-brownian.tex:47`. `P_u = e^{-cβ²u} 𝐇_uᵗ 𝐇_u` agrees for each fixed `u` almost surely
with `e^{-cβ²u} Y_uᵗ Y_u`, `Y` a continuous version of `𝐇`
(`exists_isContinuousVersion_leftBrownian`); a countable family of times is handled at once.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- If `s_N → t` then `P_{s_N} → P_t` in probability. -/
theorem tendstoInMeasure_gramP (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {s : ℕ → ℝ≥0} {t : ℝ≥0}
    (hs : Tendsto s atTop (𝓝 t)) :
    TendstoInMeasure P (fun N ω => Matrix.of.symm (gramP hG β (s N) ω)) atTop
      (fun ω => Matrix.of.symm (gramP hG β t ω)) := by
  obtain ⟨Y, hYm, hYc, hYae⟩ := exists_isContinuousVersion_leftBrownian hG β
  let Q : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun u ω =>
    Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)
  have hQm : ∀ u, Measurable (fun ω => Matrix.of.symm (Q u ω)) := fun u =>
    (measurable_smul_transpose_mul _).comp (hYm u)
  have hQc : ∀ ω, Continuous fun u => Q u ω := fun ω => by
    refine Continuous.smul (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).neg)) ?_
    exact (hYc ω).matrix_transpose.matrix_mul (hYc ω)
  have hgrid : ∀ u, gramP hG β u =ᵐ[P] Q u := fun u => by
    filter_upwards [hYae u] with ω hω
    simp only [gramP, Q, hω]
  have h1 : TendstoInMeasure P (fun N ω => Matrix.of.symm (Q (s N) ω)) atTop
      (fun ω => Matrix.of.symm (Q t ω)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N => (hQm _).aestronglyMeasurable) (.of_forall fun ω => ?_)
    exact ((hQc ω).tendsto t).comp hs
  exact h1.congr (fun N => (hgrid (s N)).mono fun ω h => by simp only [h])
    ((hgrid t).mono fun ω h => by simp only [h])

end MatrixChaos
