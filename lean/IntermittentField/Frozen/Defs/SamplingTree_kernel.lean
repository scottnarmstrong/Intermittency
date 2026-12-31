module

public import IntermittentField.Frozen.Defs.SamplingTree

/-! # `SamplingTree.kernel`

Source: *The intermittent field*, `sections/01-statements.tex:280-282`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

namespace SamplingTree

variable {V : ℕ}

open Classical in
/-- The probability of the cell `Q_v = 3^{s(v)} q_v + □_{s(v)}` given the cells of the other
vertices (Definition 3.5): uniform in `𝒞_{s(root)}(□_{m−2})` at the root; for `w ≠ root` with parent
`v`, uniform in `𝒞_{s(w)}(Q_v)` (probability `3^{−d(s(v)−s(w))}`) or the prescribed cell
`y + a_w + □_{s(w)}`, `y = 3^{s(v)} q_v`. -/
@[expose] def kernel (S : SamplingTree d V) (q : Fin V → Fin d → ℤ) (w : Fin V) : ℝ≥0∞ :=
  if w = S.root then
    (if q w ∈ cellIndex d (S.scale w) (S.outer - 2) then
      ((Nat.card (cellIndex d (S.scale w) (S.outer - 2)) : ℝ≥0∞)⁻¹) else 0)
  else
    match S.addr w with
    | none =>
      if q w - (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) ∈
          cellIndex d (S.scale w) (S.scale (S.parent w)) then
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent w) - S.scale w).toNat) else 0
    | some a =>
      if q w = (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) + a then 1
      else 0

end SamplingTree

end

end IntermittentField
