module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The parameters of §13 (Proposition `p.clt`): definitions

`sections/10-clt.tex:39-47` and `01-statements.tex:544` (`e.clt.K`). Pure real-number definitions: `k`, `n - n₁`, `K`,
`N`, `n - n₂`, `k₀`, `ϑ`, `η₀`, `η₁` and the error function `η(γ, m - n)`. The input constants (`C`, `c_ex`, `s₊`,
`s₋`) are arguments. -/

public section

namespace LagrangianIntermittency.Invariance

open Real

/-- `k = ⌊γ^{-1/16}⌋` (`10:47`). -/
@[expose] noncomputable def ltpar_k (γ : ℝ) : ℕ := ⌊γ ^ (-(1 / 16 : ℝ))⌋₊

/-- `n - n₁ = ⌊log₃ k / 15⌋` (`10:47`). -/
@[expose] noncomputable def ltpar_dn1 (γ : ℝ) : ℕ := ⌊logb 3 (ltpar_k γ) / 15⌋₊

/-- `K = min {⌈|log₃ γ|/24⌉, ⌊(m-n)/2⌋ - 4}` with `r = m - n` (`e.clt.K`). -/
@[expose] noncomputable def ltpar_K (γ : ℝ) (r : ℤ) : ℤ := min ⌈|logb 3 γ| / 24⌉ (r / 2 - 4)

/-- `N = min {⌊γ^{-1/500}⌋, ⌊3^{K/2}⌋}` (`10:47`). -/
@[expose] noncomputable def ltpar_N (γ : ℝ) (K : ℤ) : ℕ :=
  min ⌊γ ^ (-(1 / 500 : ℝ))⌋₊ ⌊(3 : ℝ) ^ ((K : ℝ) / 2)⌋₊

/-- `n - n₂ = ⌊log₃ N / 4⌋` (`10:47`). -/
@[expose] noncomputable def ltpar_dn2 (γ : ℝ) (K : ℤ) : ℕ := ⌊logb 3 (ltpar_N γ K) / 4⌋₊

/-- `k₀`, the least integer `≥ 0` with `3^{7k₀/4} ≥ 4 s₊` (`10:39`; see `ltpar_k0_spec`). -/
@[expose] noncomputable def ltpar_k0 (sp : ℝ) : ℕ := ⌈(4 / 7) * logb 3 (4 * sp)⌉₊

/-- `ϑ = exp (-c_ex 9^{K-k₀} / 36)` (`10:39`). -/
@[expose] noncomputable def ltpar_theta (cex : ℝ) (k₀ : ℕ) (K : ℤ) : ℝ :=
  exp (-(1 / 36) * cex * (9 : ℝ) ^ (K - k₀))

/-- `η₀(s) = C (γ^{1/8}/s + (1 + √s₊) γ^{1/240} + ϑ)` (`10:39`), with `K` given. -/
@[expose] noncomputable def ltpar_eta0 (C cex sp γ : ℝ) (K : ℤ) (s : ℝ) : ℝ :=
  C * (γ ^ (1 / 8 : ℝ) / s + (1 + √sp) * γ ^ (1 / 240 : ℝ) + ltpar_theta cex (ltpar_k0 sp) K)

/-- `η₁ = C(1+√s₊) N^{-1/4} + 2N exp(-c_ex N^{1/2}/(2s₊)) + N(η₀(s₊/N) + 5ϑ)` (`10:112`). -/
@[expose] noncomputable def ltpar_eta1 (C cex sp γ : ℝ) (K : ℤ) : ℝ :=
  C * (1 + √sp) * (ltpar_N γ K : ℝ) ^ (-(1 / 4 : ℝ)) +
    2 * ltpar_N γ K * exp (-(cex * √(ltpar_N γ K : ℝ) / (2 * sp))) +
    ltpar_N γ K * (ltpar_eta0 C cex sp γ K (sp / ltpar_N γ K) +
      5 * ltpar_theta cex (ltpar_k0 sp) K)


end LagrangianIntermittency.Invariance
