module

import MatrixChaos.Provider.tendsto_kernel_of_doubleLimitHyp
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp

/-! # `tendsto_kernel_of_doubleLimitHyp`

Source: *Matrix multiplicative chaos*, `sections/06-pf-brownian.tex:50-58`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- Lemma 6.1(i), (e.tree.limit.kernel): for every bounded continuous `k` on `ℝ^d` with
`k(z) → 0` as `|z| → ∞`, all `i, j` and every `τ ≥ 0` with `τ ≠ λ_ij`,
`1{τ < γ (u_i ∧ u_j)} k(e^{τ/γ} (x_i - x_j)) → 1{τ < λ_ij} k(0)` as `γ → 0`. -/
theorem tendsto_kernel_of_doubleLimitHyp {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hkc : Continuous k) (hkb : ∃ C, ∀ z, |k z| ≤ C)
    (hk0 : Tendsto k (Bornology.cobounded _) (𝓝 0)) (i j : Fin m) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτij : τ ≠ lam₂ i j) :
    Tendsto (fun γ => (if τ < γ * min (u γ i) (u γ j) then (1 : ℝ) else 0)
        * k (Real.exp (τ / γ) • (x γ i - x γ j)))
      (𝓝[>] 0) (𝓝 ((if τ < lam₂ i j then (1 : ℝ) else 0) * k 0)) :=
  by exact MatrixChaos.Provider.tendsto_kernel_of_doubleLimitHyp hu h hkc hkb hk0 i j hτ hτij

end MatrixChaos
