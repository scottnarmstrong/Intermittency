module

public import SpontaneousStochasticity.Interfaces.Dirmean

import SpontaneousStochasticity.Dirmean.CellPotential

/-! # The fine partition of unity used in local block pairing -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization
open Interfaces.Dirmean

/-- The fine partition for `e.crude.localization` at `sections/05-contraction.tex:458–461`. The
potential interface supplies `l.dirichlet.matrix.mean` (potentials). Applying its bump estimate at
total scale `m` gives the required lattice spacing, uniform scaled derivative bound, and compact
support strictly inside the fine cube. -/
theorem localBlock_finePartition
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ, ∃ χ : Vec d → ℝ,
      isDirichletCellBump m C χ ∧ tsupport χ ⊆ openCube 0 ((3 : ℝ) ^ m) := by
  obtain ⟨C, hC, hχ⟩ := Dirmean.dirichletMatrixMeanPotentials.1 d hd
  refine ⟨C, hC, fun m => ?_⟩
  let k := dirichletCellMinScale d
  have hm : m - k + k = m := sub_add_cancel m k
  obtain ⟨χ, hχ⟩ := (hχ (m - k) k le_rfl).1
  rw [hm] at hχ
  refine ⟨χ, hχ, hχ.2.2.1.trans ?_⟩
  intro x hx
  apply Set.mem_pi.2
  intro i hi
  have hxi := Set.mem_pi.1 hx i hi
  change 0 - (2 / 3 * (3 : ℝ) ^ m) / 2 < x i ∧
    x i < 0 + (2 / 3 * (3 : ℝ) ^ m) / 2 at hxi
  change 0 - (3 : ℝ) ^ m / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ m / 2
  have hp : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
  exact ⟨by linarith only [hxi.1, hp], by linarith only [hxi.2, hp]⟩

end SpontaneousStochasticity.LocalBlock
