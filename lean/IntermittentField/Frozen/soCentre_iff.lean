module

import IntermittentField.Provider.soCentre_iff
public import AnomalousScaling.SecondOrder.Crude.Chain

/-! # `soCentre_iff`

Source: *The intermittent field*, `sections/01-statements.tex:562-567`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The cell `Q^{(k)}` of (4.12), the cell of scale `k ≥ n` containing `3^n y + □_n`, is
`3^n c + □_k` with `c = soCentre n (k + 2) y`, AZ's centre of the window whose inner cube contains
the cell (AZ 11:123). Its characterization is AZ's (`soCentre_dvd`, `sub_soCentre_mem`,
`soCentre_eq`): `c` is the unique `x` with `3^{k−n} ∣ x` and `y − x ∈ 𝒞_n(□_k)`. -/
theorem soCentre_iff {n k : ℤ} (hnk : n ≤ k) (y x : Fin d → ℤ) :
    ((∀ i, (3 : ℤ) ^ (k - n).toNat ∣ x i) ∧ y - x ∈ cellIndex d n k) ↔
      x = SecondOrder.soCentre n (k + 2) y :=
  by exact IntermittentField.Provider.soCentre_iff hnk y x

end

end IntermittentField
