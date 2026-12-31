module

import MatrixChaos.Provider.isTreeData_of_doubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp

/-! # `isTreeData_of_doubleLimitHyp`

Source: *Matrix multiplicative chaos*, `sections/06-pf-brownian.tex:50-58`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- Lemma 6.1(i), first assertion: the limits in (e.double.hyp) satisfy (e.tree.data). -/
theorem isTreeData_of_doubleLimitHyp {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) :
    IsTreeData lam lam₂ :=
  by exact MatrixChaos.Provider.isTreeData_of_doubleLimitHyp hu h

end MatrixChaos
