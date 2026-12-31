module

public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
import MatrixChaos.Tree.Kernel.Data

/-! Proof of `MatrixChaos.isTreeData_of_doubleLimitHyp`.

Lemma 6.1(i), first assertion (`sections/06-pf-brownian.tex:69`): with
`d_ij = |x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j}` one has `d_ii = e^{-u_i}`, `d_ij = d_ji ≥ e^{-u_i}` and
`d_ik ≤ 2 (d_ij ∨ d_jk)`; the relations (e.tree.data) follow in the limit `γ → 0`. -/

public section

open Filter Topology Real

namespace MatrixChaos.Provider

theorem isTreeData_of_doubleLimitHyp {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) :
    IsTreeData lam lam₂ :=
  Tree.isTreeData_of_doubleLimit hu h

end MatrixChaos.Provider
