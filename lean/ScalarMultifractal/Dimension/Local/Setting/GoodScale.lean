module

public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Shared.Ellipticity

/-! # Consequences of the condition (T1) for the coefficients (Section 5.4)

Source: `sections/05-dimension.tex:111-113` and `149`. On a cube `x + □_r` with `e(x + □_r; m) ≤ 1`
the coarse-grained ellipticity constants of the centred field `a_m - (k_m - k_r)_{x+□_r}` have the
upper bounds `Λ ≤ 16 σ̄_r` and `λ⁻¹ ≤ 16 σ̄_r⁻¹`; at the matching cutoff `m = r` the centred field is
`a_r`. This is applied on `W_I` with `m = l + 2` and on `x + □_r`, `l + 2 ≤ r ≤ l + 2 + b`, with
`m = 0`. The comparisons of `σ̄_{l+2}` with `σ̄_{l+2+b}` and with `3^{γ(l+2)}` are AZ's
`Prelim.effectiveDiffusivity_comparisons`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- At the matching cutoff nothing is subtracted: `e(x + □_r; r) = ℰ_s(x + □_r; a_r, σ̄_r)`. -/
theorem cubeError_self [NeZero d] (M : ABKModel d) (x : Vec d) (r : ℤ) (s : ℝ)
    (ω : ℤ → ShellField d) :
    cubeError M r x r s ω = homogErrorS s 1 x r (coeffField M.nu r ω) (sigmaBar M r) := by
  have h : Root.rootCutoffShift M.nu 1 x r r ω = 0 := by
    ext i j
    simp [Root.rootCutoffShift, volumeAverageMat, volumeAverage]
  simp only [cubeError, h, sub_zero]

/-- If `e(x + □_r; m) ≤ 1` then `Λ_{τ,q} ≤ 16 σ̄_r` and `λ_{τ,q}⁻¹ ≤ 16 σ̄_r⁻¹` on `x + □_r` for the
centred field, for `q = 2` and `τ ≥ 1/32`, and for `q = 1` and `τ ≥ 1/16`. -/
theorem ellipticity_le_of_cubeError_le_one [NeZero d] (M : ABKModel d) {m : ℤ} (x : Vec d) {r : ℤ}
    (ω : ℤ → ShellField d) (he : cubeError M m x r (1 / 32) ω ≤ 1) {τ q : ℝ}
    (hq : q = 2 ∧ 1 / 32 ≤ τ ∨ q = 1 ∧ 1 / 16 ≤ τ) :
    let b : CoeffField d := fun z ↦ coeffField M.nu m ω z - Root.rootCutoffShift M.nu 1 x r m ω
    upperEllipticity τ (.finite q) 1 x r b ≤ 16 * sigmaBar M r ∧
      (lowerEllipticity τ (.finite q) 1 x r b)⁻¹ ≤ 16 * (sigmaBar M r)⁻¹ := by
  intro b
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hτ : 0 < τ := by rcases hq with h | h <;> linarith [h.2]
  have hadm : (Book.Ch02.MultiscaleExponent.finite q).IsAdmissible := by
    rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hU : 0 ≤ upperEllipticity τ (.finite q) 1 x r b := LambdaSq_nonneg _ _ hτ hadm
  have hL : 0 ≤ (lowerEllipticity τ (.finite q) 1 x r b)⁻¹ :=
    inv_nonneg.2 (lambdaSq_nonneg _ _ hτ hadm)
  have h := LocalStability.ellipticity_le_of_homogErrorS (r := 1 / 32) (τ := τ) (q := q)
    (by norm_num) hσ (hq.imp_right fun h ↦ ⟨h.1, by linarith [h.2]⟩) 1 x r b
  have he0 : 0 ≤ homogErrorS (1 / 32) 1 x r b (sigmaBar M r) := homogErrorS_nonneg (by norm_num) ..
  have he1 : homogErrorS (1 / 32) 1 x r b (sigmaBar M r) ≤ 1 := he
  have h16 : 4 * (1 + homogErrorS (1 / 32) 1 x r b (sigmaBar M r)) ^ 2 ≤ 16 := by
    nlinarith only [he0, he1]
  have h1 := mul_nonneg (inv_nonneg.2 hσ.le) hU
  have h2 := mul_nonneg hσ.le hL
  constructor
  · rw [mul_comm, ← inv_mul_le_iff₀ hσ]
    linarith only [h, h16, h2]
  · rw [← div_eq_mul_inv, le_div_iff₀ hσ, mul_comm]
    linarith only [h, h16, h1]

end ScalarMultifractal.Dimension.Local
