module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
import AnomalousScaling.Exports.ShellSets
import IntermittentField.Exponents.Projections.ShellWeights

/-!
# Proposition 5.4(b), Step 2: the Gaussian moment of `ψ_Z`

`sections/03-moments.tex:99`: `E exp(c ψ_Z²) ≤ 2` "by its proof", i.e. by AZ Lemma 8.6(c) on a set of diameter at most
`C₀ 3^i`, applied with the discounts `3^{-(1-γ)(k-i)}` of mass at most one, and the comparison of the sum over
`i < k ≤ m` with the series.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- **`E exp(c ψ_Z²) ≤ 2`**, with `c ∈ (0, 1]` depending only on `d` and `C₀`, for every model of `γ ≤ 1/4`,
scales `i ≤ m` and set `U` of diameter at most `C₀ 3^i`. -/
theorem qiresample_psi_exp_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ M : ABKModel d, M.gamma ≤ 1 / 4 → ∀ (i m : ℤ) (U : Set (Vec d)),
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * exprojShellPsi M.gamma U i m ω ^ 2)) ∂M.P.toMeasure ≤ 2 := by
  obtain ⟨c, hc, hc1, H⟩ := Exports.shellSeries_gaussian_of_diam_le d hC₀
  refine ⟨c, hc, hc1, fun M hγ i m U hU ↦ ?_⟩
  obtain ⟨hα, hsum⟩ := exproj_shell_weights i hγ
  obtain ⟨hfin, hexp, -⟩ := H M i U hU
    (fun k : {k : ℤ // i < k} ↦ (3 : ℝ) ^ (-(1 - M.gamma) * ((k.1 - i : ℤ) : ℝ)))
    (fun k ↦ Real.rpow_nonneg three_pos.le _) hα hsum
  refine le_trans (lintegral_mono_ae ?_) hexp
  filter_upwards [hfin] with ω hω
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exproj_shellPsi_nonneg _ _ _ _ _) ?_ 2) hc.le))
  unfold exprojShellPsi
  rw [← Finset.sum_subtype_of_mem (fun k ↦ (3 : ℝ) ^ (-(1 - M.gamma) * ((k - i : ℤ) : ℝ)) *
    exprojShellSize M.gamma U k ω) (p := fun k : ℤ ↦ i < k) (s := Finset.Ioc i m)
    fun k hk ↦ (Finset.mem_Ioc.1 hk).1]
  exact hω.sum_le_tsum _ fun k _ ↦ mul_nonneg (Real.rpow_nonneg three_pos.le _) (exproj_shellSize_nonneg _ _ _ _)

end QuenchedIntermittency.Moments
