module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthogonality of martingale differences for a forward filtration

If `f k` is square integrable, `𝓖 (k + 1)`-measurable and conditionally centred given `𝓖 k`, the
terms of `∑ f k` are pairwise orthogonal in `L²`. This is the isometry behind the sums of
Kunita's field integral (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace MatrixChaos

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Pythagoras for martingale differences along a finite chain of σ-algebras. -/
theorem kunita_integral_norm_sum_sq {𝓖 : ℕ → MeasurableSpace Ω} {N : ℕ}
    (hle : ∀ k ≤ N, 𝓖 k ≤ mΩ) (hmono : ∀ k < N, 𝓖 k ≤ 𝓖 (k + 1)) {f : ℕ → Ω → F}
    (hf : ∀ k < N, MemLp (f k) 2 P) (hm : ∀ k < N, StronglyMeasurable[𝓖 (k + 1)] (f k))
    (hc : ∀ k < N, P[f k | 𝓖 k] =ᵐ[P] 0) :
    ∫ ω, ‖∑ k ∈ range N, f k ω‖ ^ 2 ∂P = ∑ k ∈ range N, ∫ ω, ‖f k ω‖ ^ 2 ∂P := by
  have hS : ∀ n ≤ N, MemLp (fun ω => ∑ k ∈ range n, f k ω) 2 P ∧
      StronglyMeasurable[𝓖 n] (fun ω => ∑ k ∈ range n, f k ω) := fun n => by
    induction n with
    | zero => exact fun _ => ⟨by simp, by simpa using (stronglyMeasurable_const (b := (0 : F)))⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      simp only [sum_range_succ]
      exact ⟨h1.add (hf n (by omega)), (h2.mono (hmono n (by omega))).add
        ((hm n (by omega)).mono (le_refl _))⟩
  have key : ∀ n ≤ N, ∫ ω, ‖∑ k ∈ range n, f k ω‖ ^ 2 ∂P = ∑ k ∈ range n, ∫ ω, ‖f k ω‖ ^ 2 ∂P :=
    fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨hS1, hS2⟩ := hS n (by omega)
      have hfn := hf n (by omega)
      have hsq := (memLp_two_iff_integrable_sq_norm hS1.aestronglyMeasurable).1 hS1
      have hfsq := (memLp_two_iff_integrable_sq_norm hfn.aestronglyMeasurable).1 hfn
      have hin : Integrable (fun ω => ⟪∑ k ∈ range n, f k ω, f n ω⟫) P :=
        (hS1.norm.integrable_mul hfn.norm).mono'
          (hS1.aestronglyMeasurable.inner hfn.aestronglyMeasurable)
          (ae_of_all _ fun ω => norm_inner_le_norm _ _)
      have horth : ∫ ω, ⟪∑ k ∈ range n, f k ω, f n ω⟫ ∂P = 0 := by
        have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := P) (innerSL ℝ) hS2 hin
          (hfn.integrable one_le_two)
        rw [← integral_condExp (μ := P) (f := fun ω => ⟪∑ k ∈ range n, f k ω, f n ω⟫)
          (hle n (by omega))]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpull, hc n (by omega)] with ω h₁ h₂
        refine h₁.trans ?_
        change innerSL ℝ _ (P[f n | 𝓖 n] ω) = _
        rw [h₂]
        simp
      have hexp : ∀ ω, ‖∑ k ∈ range (n + 1), f k ω‖ ^ 2 = ‖∑ k ∈ range n, f k ω‖ ^ 2 +
          2 * ⟪∑ k ∈ range n, f k ω, f n ω⟫ + ‖f n ω‖ ^ 2 := fun ω => by
        rw [sum_range_succ, norm_add_sq_real]
      simp only [hexp]
      rw [integral_add (hsq.fun_add (hin.const_mul 2)) hfsq, integral_add hsq (hin.const_mul 2),
        integral_const_mul, horth, ih (by omega), sum_range_succ]
      ring
  exact key N le_rfl

end MatrixChaos
