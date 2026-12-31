module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Dirmean.Potential

/-! # The cell partition and affine Dirichlet potentials -/

public section

namespace SpontaneousStochasticity.Dirmean

open Interfaces.Dirmean

/-- The partition bump has the prescribed mean, and the affine-trace
Dirichlet potential has a unique class, as in sections/05-contraction.tex:399. -/
theorem dirichletMatrixMeanPotentials : dirichletMatrixMeanPotentialsStmt := by
  refine ⟨?_, dirichletCellPotentialExistsUnique⟩
  intro d _
  obtain ⟨C, hC, h⟩ := exists_dirichlet_cell_bump d
  exact ⟨C, hC, fun m k _ => ⟨h (m + k), fun _ hψ => dirichlet_cell_bump_average hψ⟩⟩

end SpontaneousStochasticity.Dirmean
