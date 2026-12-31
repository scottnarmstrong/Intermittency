module

public import IntermittentField.Signed.Ninth.Seq
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Sobolev.Basic.Dual

/-!
# Deterministic tail estimates for a sequence of linear functionals

`sections/07-inviscid.tex:290-296`. For linear functionals `f k` on matrix tests with
`D_k = ‖f k - f (k+1)‖_{H^{-s}}`, a test `Φ` satisfies `|f k Φ - f (k+1) Φ| ≤ ‖Φ‖_{H^s} D_k`. If `∑ D_k < ∞`,
the pairings converge for every `Φ`; and then `‖f m - T‖_{H^{-s}} ≤ ∑_k D_{m+k}`, hence `‖g - T‖_{H^{-s}}` and
`‖g - f m‖_{H^{-s}}` differ by at most the tail.
-/

public section

open Filter Topology MatrixChaos
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The increments of a sequence of linear functionals are bounded by the dual norm of the increment. -/
theorem cnlim_edist_le {f : ℕ → CnTest d → ℝ} (hf : ∀ k, IsLinearMap ℝ (f k)) (s : ℝ) (Φ : CnTest d) (n : ℕ) :
    edist (f n Φ) (f (n + 1) Φ) ≤ sobolevNormSq s Φ ^ (1 / 2 : ℝ) *
      sobolevNegNorm s (fun Ψ ↦ f n Ψ - f (n + 1) Ψ) := by
  rw [edist_eq_enorm_sub]
  exact enorm_le_sobolevNegNorm (L := fun Ψ ↦ f n Ψ - f (n + 1) Ψ) (fun c Ψ ↦ by
    simp only [(hf n).map_smul, (hf (n + 1)).map_smul, smul_eq_mul, mul_sub]) Φ

/-- If the increments are summable in `H^{-s}`, the pairings converge for every test. -/
theorem cnlim_exists_tendsto {f : ℕ → CnTest d → ℝ} (hf : ∀ k, IsLinearMap ℝ (f k)) (s : ℝ)
    (hD : ∑' n, sobolevNegNorm s (fun Ψ ↦ f n Ψ - f (n + 1) Ψ) ≠ ⊤) (Φ : CnTest d) :
    ∃ l, Tendsto (fun n ↦ f n Φ) atTop (𝓝 l) := by
  have hN : sobolevNormSq s Φ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (sobolevNormSq_lt_top s Φ).ne).ne
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top
    (fun n ↦ sobolevNormSq s Φ ^ (1 / 2 : ℝ) * sobolevNegNorm s (fun Ψ ↦ f n Ψ - f (n + 1) Ψ))
    (fun n ↦ cnlim_edist_le hf s Φ n) ?_)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hN hD

/-- **The tail estimate**: if `f n Φ → T Φ` for every `Φ`, then `‖f m - T‖_{H^{-s}} ≤ ∑_k D_{m+k}`. -/
theorem cnlim_tail_le {f : ℕ → CnTest d → ℝ} (hf : ∀ k, IsLinearMap ℝ (f k)) {T : CnTest d → ℝ} (s : ℝ)
    (hT : ∀ Φ, Tendsto (fun n ↦ f n Φ) atTop (𝓝 (T Φ))) (m : ℕ) :
    sobolevNegNorm s (fun Φ ↦ f m Φ - T Φ) ≤
      ∑' k, sobolevNegNorm s (fun Ψ ↦ f (m + k) Ψ - f (m + k + 1) Ψ) := by
  refine iSup₂_le fun Φ hΦ ↦ ?_
  have h := edist_le_tsum_of_edist_le_of_tendsto
    (fun n ↦ sobolevNormSq s Φ ^ (1 / 2 : ℝ) * sobolevNegNorm s (fun Ψ ↦ f n Ψ - f (n + 1) Ψ))
    (fun n ↦ cnlim_edist_le hf s Φ n) (hT Φ) m
  rw [ENNReal.tsum_mul_left, edist_eq_enorm_sub] at h
  refine h.trans ?_
  calc sobolevNormSq s Φ ^ (1 / 2 : ℝ) * _ ≤ 1 * _ := by
        gcongr
        exact ENNReal.rpow_le_one hΦ (by norm_num)
    _ = _ := one_mul _

/-- Two-sided comparison of `‖g - T‖` with `‖g - f m‖` up to the tail. -/
theorem cnlim_comp_le {f : ℕ → CnTest d → ℝ} (hf : ∀ k, IsLinearMap ℝ (f k)) {T g : CnTest d → ℝ} (s : ℝ)
    (hT : ∀ Φ, Tendsto (fun n ↦ f n Φ) atTop (𝓝 (T Φ))) (m : ℕ) :
    sobolevNegNorm s (fun Φ ↦ g Φ - f m Φ) ≤ sobolevNegNorm s (fun Φ ↦ g Φ - T Φ) +
      ∑' k, sobolevNegNorm s (fun Ψ ↦ f (m + k) Ψ - f (m + k + 1) Ψ) := by
  have h1 : (fun Φ ↦ g Φ - f m Φ) = (fun Φ ↦ g Φ - T Φ) + fun Φ ↦ T Φ - f m Φ := by
    funext Φ; simp
  have h2 : sobolevNegNorm s (fun Φ ↦ T Φ - f m Φ) = sobolevNegNorm s (fun Φ ↦ f m Φ - T Φ) := by
    unfold sobolevNegNorm
    simp only [enorm_sub_rev (T _)]
  rw [h1]
  refine (sobolevNegNorm_add_le s _ _).trans ?_
  rw [h2]
  exact add_le_add le_rfl (cnlim_tail_le hf s hT m)

end IntermittentField
