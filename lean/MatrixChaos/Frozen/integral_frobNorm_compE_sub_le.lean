module

import MatrixChaos.Provider.integral_frobNorm_compE_sub_le
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_frobNorm_compE_sub_le`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:296`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Theorem 3.6(i): for every `Λ < ∞` there is `C(d, Q, Λ) < ∞` such that, for all `γ > 0`,
`x ∈ ℝ^d` and `0 ≤ u ≤ Λ/γ`, `E[|E_u(x) - N_u(x)|_F²] ≤ C(d, Q, Λ) γ`, where `N_u(x)` is the
solution at `s = 0` of `N(s) = Id + β ∫_s^u N(r) (DW(dr̂, x))ᵗ` (every `L²(P)` limit of its dyadic
Euler products), `β = γ^{1/2}`. The constant is chosen before the probability space, the noise
and the flow. -/
theorem integral_frobNorm_compE_sub_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W (fun _ => γ) φ →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0), (u : ℝ) ≤ Λ / γ →
      ∀ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct
          (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) (Real.sqrt γ) u (2 ^ n))
          atTop N →
        Integrable (fun ω => frobNorm (compE φ 0 u ω x - N ω) ^ 2) P ∧
          ∫ ω, frobNorm (compE φ 0 u ω x - N ω) ^ 2 ∂P ≤ C * γ :=
  by exact MatrixChaos.Provider.integral_frobNorm_compE_sub_le hd hQ Λ

end MatrixChaos
