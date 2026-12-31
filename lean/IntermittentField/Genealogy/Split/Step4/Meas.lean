module

public import IntermittentField.Genealogy.Split.Start.Ending
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Descent.Tile

/-! # Measurability of `𝔹̃` (Step 4 of Lemma 9.2, `06:84`)

The tuple `𝔹̃_i = 𝔹_{W_{s'}(Q_i),Q_i}` (`gnsplitBt`) is a.e. measurable in `(u, ω)` if `u + r_i ∈ □_{m-2}` a.s.,
`s' ≤ m`, as `gnsplitB` is. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

theorem gnsplitBt_aemeasurable [NeZero d] (M : ABKModel d) {s m : ℤ} {k : ℕ} {n : Fin k → ℤ}
    (hn : ∀ i, n i ≤ s - 2) (hs : s ≤ m) (r : Fin k → Vec d) (μ : Measure (Vec d)) [SFinite μ]
    (hr : ∀ i, ∀ᵐ u ∂μ, u + r i ∈ cube (0 : Vec d) (m - 2)) :
    AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ gnsplitBt M s n r p.1 p.2) (μ.prod M.P.toMeasure) := by
  refine aemeasurable_pi_iff.2 fun i ↦ gnsplit_aemeasurable_cellOf μ (n i) (r i) (S := cellIndex d (n i) (m - 2))
    (fun z ω ↦ cubeMatrix M.nu_pos s (descentCentre (n i) s z) (cube (latticePt (n i) z) (n i)) ω)
    (fun z hz ↦ gndesc_aemeasurable_cubeMatrix M s _ (cube_isDomain _ _).1.measurableSet
      (gndesc_cube_subset_descentCentre (hn i) (by omega) hz)) ?_
  filter_upwards [hr i] with u hu
  exact gndesc_cellOf_mem (by linarith [hn i]) hu

end IntermittentField
