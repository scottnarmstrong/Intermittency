module

public import AnomalousScaling.Frozen.Defs.cellIndex

/-! # `SamplingTree`

Source: *The intermittent field*, `sections/01-statements.tex:280-282`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A sampling tree with outer scale `m` and vertex set `𝔙 = Fin V` (Definition 3.5, `01-statements.tex:281`).
The rooted tree is the parent map (`parent root = root`, every vertex reaches the root). The rule of a vertex
`w ≠ root` is `addr w = none` (uniform) or `addr w = some a` (prescribed, with address `a_w = 3^{s(w)} a`,
`a ∈ 𝒞_{s(w)}(□_{s(v)})`, `v` the parent). The root's cell is uniform in `𝒞_{s(root)}(□_{m−2})`, recorded as
`addr root = none`. -/
structure SamplingTree (d V : ℕ) where
  /-- The outer scale `m`. -/
  outer : ℤ
  /-- The root. -/
  root : Fin V
  /-- The parent of a vertex (`parent root = root`). -/
  parent : Fin V → Fin V
  parent_root : parent root = root
  reach_root : ∀ v, ∃ k : ℕ, parent^[k] v = root
  /-- The scales `s(v)`. -/
  scale : Fin V → ℤ
  scale_le : ∀ v, scale v ≤ outer - 2
  scale_lt : ∀ w, w ≠ root → scale w < scale (parent w)
  /-- The rules: `none` uniform, `some a` prescribed with address `3^{s(w)} a`. -/
  addr : Fin V → Option (Fin d → ℤ)
  addr_root : addr root = none
  addr_mem : ∀ w a, addr w = some a → a ∈ cellIndex d (scale w) (scale (parent w))
  addr_sibling : ∀ w w', w ≠ root → w' ≠ root → parent w = parent w' → addr w = addr w'
  addr_parent : ∀ w a, addr w = some a → parent w = root ∨ addr (parent w) = none

end

end IntermittentField
