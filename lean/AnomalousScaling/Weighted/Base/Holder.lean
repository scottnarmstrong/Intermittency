module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Events
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.CubeOscillationHolder
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.DiscreteScales

import AnomalousScaling.Weighted.Base.HolderBox

/-!
# Hölder readout at the bottom of the tree

The discrete oscillation estimate on lattice cubes gives a Hölder representative
on the inner window, with a constant uniform up to exponent one (AZ 08:373).
-/

public section

open MeasureTheory Homogenization Metric
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- The lattice oscillation bound of (08:371) implies the uniform Hölder bound
on the inner cube of (08:373). The exponent gap is `1/h` in the application. -/
theorem exists_baseHolder_of_lattice_oscillation (d : ℕ) [NeZero d] :
    ∃ C ≥ (1 : ℝ), ∀ (l : ℤ) (f : Vec d → ℝ), MemScalarL2 (cube 0 l) f →
      ∀ {β K : ℝ}, 0 ≤ β → β ≤ 1 / 2 → 0 ≤ K →
      (∀ j ≤ l - 1, ∀ v ∈ latticeCubeSet d (j - 1) (l - 2),
        cubeOscillation (cube (triadicLatticePoint (j - 1) v) j) j f ≤
          K * (3 : ℝ) ^ (β * ((l : ℝ) - j))) →
      ∃ g : Vec d → ℝ, g =ᵐ[volume.restrict (cube (0 : Vec d) (l - 2))] f ∧
        HolderSeminormBoundOn (cube (0 : Vec d) (l - 2)) (1 - β)
          (C * K * (3 : ℝ) ^ (β * l)) g := by
  obtain ⟨C, hC, h⟩ := exists_baseHolder_on_interior_cube d
  exact ⟨C, hC, fun l ↦ h l (l - 2) le_rfl (by omega)⟩

end AnomalousScaling.Weighted
