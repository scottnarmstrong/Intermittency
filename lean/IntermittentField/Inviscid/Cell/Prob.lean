module

public import IntermittentField.Inviscid.Derivative.Family
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Step 2 of Theorem 3.1(a), the probabilistic step (07:90–92)

"Hölder's inequality in `ℙ`, (e.inv.upper) and (e.inv.pre.moments) give (e.inv.cell)": the supremum over `g`
of the pairings is bounded pointwise by a measurable deterministic bound `c · Θ · (1+E) · Y · (1+H)²`
(`Θ` the SS score, `E` the localized adjoint error, `Y = 3^{(1-α)X}`, `H` the majorant of `H/σ̄_n`), and
its `ℙ`-integral is bounded by the product of the `L^p(ℙ)` norms of the four factors with the exponents
`4, 16, 4, 32/7` (`1/4 + 1/16 + 1/4 + 7/16 = 1`). -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder with four factors: `∫ A B C D² ≤ ‖A‖₄ ‖B‖₁₆ ‖C‖₄ ‖D‖_{32/7}²`. -/
theorem ivcell_holder4 {A B C D : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hC : AEMeasurable C μ) (hD : AEMeasurable D μ) :
    ∫⁻ ω, A ω * B ω * C ω * D ω ^ 2 ∂μ ≤
      (∫⁻ ω, A ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) * (∫⁻ ω, B ω ^ (16 : ℝ) ∂μ) ^ (1 / 16 : ℝ) *
        (∫⁻ ω, C ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
          ((∫⁻ ω, D ω ^ (32 / 7 : ℝ) ∂μ) ^ (7 / 32 : ℝ)) ^ 2 := by
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 4))
    (f := ![fun ω ↦ A ω ^ (4 : ℝ), fun ω ↦ B ω ^ (16 : ℝ), fun ω ↦ C ω ^ (4 : ℝ),
      fun ω ↦ D ω ^ (32 / 7 : ℝ)]) (p := ![1 / 4, 1 / 16, 1 / 4, 7 / 16])
    (by intro i _; fin_cases i <;> simp; all_goals fun_prop (disch := assumption))
    (by simp [Fin.sum_univ_four]; norm_num) (by intro i _; fin_cases i <;> simp; all_goals norm_num)
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  have hpt : ∀ ω, (A ω ^ (4 : ℝ)) ^ (1 / 4 : ℝ) * (B ω ^ (16 : ℝ)) ^ (1 / 16 : ℝ) *
      (C ω ^ (4 : ℝ)) ^ (1 / 4 : ℝ) * (D ω ^ (32 / 7 : ℝ)) ^ (7 / 16 : ℝ) =
      A ω * B ω * C ω * D ω ^ 2 := by
    intro ω
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have hD2 : ((∫⁻ ω, D ω ^ (32 / 7 : ℝ) ∂μ) ^ (7 / 32 : ℝ)) ^ 2 =
      (∫⁻ ω, D ω ^ (32 / 7 : ℝ) ∂μ) ^ (7 / 16 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hD2]
  simpa only [hpt] using key

/-- Minkowski for `1 + f` on a probability space: `‖1 + f‖_p ≤ 1 + ‖f‖_p`. -/
theorem ivcell_lp_one_add [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ ω, (1 + f ω) ^ p ∂μ) ^ (1 / p) ≤ 1 + (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  have h := ENNReal.lintegral_Lp_add_le (μ := μ) (f := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const hf hp
  simpa [Pi.add_apply, ENNReal.one_rpow, show (0 : ℝ) < p by linarith] using h

/-- The `L^p` norm is bounded by the root of any bound of the `p`-th moment. -/
theorem ivcell_lp_le_of_lintegral_le {f : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : ∫⁻ ω, f ω ^ p ∂μ ≤ B) : (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) ≤ B ^ (1 / p) :=
  ENNReal.rpow_le_rpow h (by positivity)

/-- The fourth moment of `3^{s X}` in the form of (e.inv.pre.moments) bounds the `L⁴` norm of `Y = 3^{s X}`. -/
theorem ivcell_lp_three_rpow_le (X : Ω → ℝ) (s : ℝ) {B : ℝ≥0∞}
    (h : ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * s * X ω)) ∂μ ≤ B) :
    (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (s * X ω)) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
  refine ivcell_lp_le_of_lintegral_le (by norm_num) (le_of_eq_of_le ?_ h)
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- A bound uniform in `g` bounds the expectation of the supremum over any family of `g`; no
measurability of the supremum is needed. -/
theorem ivcell_lintegral_sup_le {G : Type*} (S : Set G) (F : G → Ω → ℝ) {Bd : Ω → ℝ≥0∞}
    (h : ∀ᵐ ω ∂μ, ∀ g ∈ S, ‖F g ω‖ₑ ≤ Bd ω) :
    ∫⁻ ω, ⨆ g ∈ S, ‖F g ω‖ₑ ∂μ ≤ ∫⁻ ω, Bd ω ∂μ :=
  lintegral_mono_ae (by filter_upwards [h] with ω hω using iSup₂_le hω)

/-- (e.inv.cell), probabilistic step: if, for all `g ∈ S`, `|F g| ≤ c Θ (1+E) Y (1+H)²` almost surely, where
the `L^p(ℙ)` norms of `Θ, E, Y, H` for `p = 4, 16, 4, 32/7` are at most `a, e, y, h`, then
`𝔼 sup_{g ∈ S} |F g| ≤ c · a (1+e) y (1+h)²`. -/
theorem ivcell_expect_sup_le [IsProbabilityMeasure μ] {G : Type*} (S : Set G) (F : G → Ω → ℝ)
    {Θ E Y H : Ω → ℝ≥0∞} (hΘ : AEMeasurable Θ μ) (hE : AEMeasurable E μ) (hY : AEMeasurable Y μ)
    (hH : AEMeasurable H μ) (c : ℝ≥0∞)
    (h : ∀ᵐ ω ∂μ, ∀ g ∈ S, ‖F g ω‖ₑ ≤ c * (Θ ω * (1 + E ω) * Y ω * (1 + H ω) ^ 2))
    {a e y k : ℝ≥0∞} (ha : (∫⁻ ω, Θ ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤ a)
    (he : (∫⁻ ω, E ω ^ (16 : ℝ) ∂μ) ^ (1 / 16 : ℝ) ≤ e)
    (hy : (∫⁻ ω, Y ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤ y)
    (hk : (∫⁻ ω, H ω ^ (32 / 7 : ℝ) ∂μ) ^ (1 / (32 / 7 : ℝ)) ≤ k) :
    ∫⁻ ω, ⨆ g ∈ S, ‖F g ω‖ₑ ∂μ ≤ c * (a * (1 + e) * y * (1 + k) ^ 2) := by
  refine (ivcell_lintegral_sup_le S F h).trans ?_
  rw [lintegral_const_mul'' _ (by fun_prop)]
  refine mul_le_mul_right ?_ c
  refine (ivcell_holder4 hΘ (aemeasurable_const.add hE) hY (aemeasurable_const.add hH)).trans ?_
  have h1 := ivcell_lp_one_add hE (p := 16) (by norm_num)
  have h2 := ivcell_lp_one_add hH (p := 32 / 7) (by norm_num)
  rw [show (1 : ℝ) / (32 / 7) = 7 / 32 by norm_num] at h2 hk
  gcongr
  · exact h1.trans (by gcongr)
  · exact h2.trans (by gcongr)



end IntermittentField
