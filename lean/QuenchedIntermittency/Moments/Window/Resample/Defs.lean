module

public import IntermittentField.Exponents.Projections.Tail

/-!
# Proposition 5.4(b), Step 2: the variables `Z`, `ℰ_Z`, `ψ_Z`

`sections/03-moments.tex:99-100`. The errors of the proof are variables `Z` as in *The intermittent field*, Lemma
11.2(a)
(`IntermittentField.exproj_tail_unif`): with the cubes `T_j = rotCube 1 (x j) i`, `0 ≤ j ≤ N`, of the scale `i`, in a
convex open set `U` of diameter at most `C₀ 3^i`, and the top cutoff `m`,
`Z = 1 + max_j ℰ_{1/32}(T_j; a_m - H, σ̄_i)`, `H` the average over `T_0` of `k_m - k_i`;
`ℰ_Z² = ∑_j ℰ_{1/32}(T_j; a_i, σ̄_i)²`; `ψ_Z` is `IntermittentField.exprojShellPsi`, the discounted sum of the shell sizes `ζ_k` (`exprojShellSize`) on `U` of the
scales `i < k ≤ m`.
`qiresample_Z_le` is the pointwise bound `Z ≤ 1 + C(1 + ℰ_Z + √γ ψ_Z)³` of that proof
(`IntermittentField.exproj_le_decomp`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- The variable `Z` of *The intermittent field*, Lemma 11.2(a): one plus the largest error of `a_m` minus its
average, on the cubes `x j + □_i`, `j ≤ N`. -/
@[expose] noncomputable def qiresampleZ (M : ABKModel d) (i m : ℤ) {N : ℕ} (x : Fin (N + 1) → Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  1 + ⨆ j : Fin (N + 1),
    homogErrorS (1 / 32) 1 (x j) i
      (fun y ↦ (coeffField M.nu m ω).toFun y - volumeAverageMat (rotCube 1 (x 0) i) (shellBand ω i m))
      (Annealed.sigmaBar M i)

/-- `ℰ_Z = (∑_j ℰ_{1/32}(x j + □_i; a_i, σ̄_i)²)^{1/2}`. -/
@[expose] noncomputable def qiresampleE (M : ABKModel d) (i : ℤ) {N : ℕ} (x : Fin (N + 1) → Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  Real.sqrt (∑ j : Fin (N + 1),
    homogErrorS (1 / 32) 1 (x j) i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i) ^ 2)

/-- **Proposition 5.4(b), Step 2: the decomposition.** `Z ≤ 1 + C(1 + ℰ_Z + √γ ψ_Z)³` pointwise, with `C` independent
of the number `N + 1` of cubes (*The intermittent field*, proof of Lemma 11.2(a)). -/
theorem qiresample_Z_le (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) (C₀ : ℝ) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {i m : ℤ}, i ≤ m → ∀ {U : Set (Vec d)}, IsOpen U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∀ {N : ℕ} (x : Fin (N + 1) → Vec d), (∀ j, rotCube 1 (x j) i ⊆ U) → ∀ ω : ℤ → ShellField d,
      qiresampleZ M i m x ω ≤
        1 + C * (1 + qiresampleE M i x ω + Real.sqrt γ * exprojShellPsi γ U i m ω) ^ 3 := by
  obtain ⟨γ₀, C, h₀, hC, H⟩ := exproj_le_decomp d hd hcstar C₀
  exact ⟨γ₀, C, h₀, hC, fun γ M hM hγ i m him U hU hc hdiam N x hx ω ↦
    H γ M hM hγ him hU hc hdiam x hx ω⟩

end QuenchedIntermittency.Moments
