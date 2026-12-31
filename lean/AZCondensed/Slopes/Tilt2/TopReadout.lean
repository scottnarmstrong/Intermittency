module

public import AZCondensed.Frozen.Defs.topObservationA
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Model.Induction.topRemainderY
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.Tilt2.FreshSupport
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Cover
import Mathlib.Topology.Metrizable.Basic

/-! # Measurability of the two arguments of the top Taylor bound. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- The leading observation and the displacement size are measurable up to a
null set on every cell of the nested top grid. -/
theorem tilt_top_readout_aemeasurable (M : ABKModel d) (n m L c : ℤ)
    (hn : n + 2 ≤ c) (hLc : c ≤ L) (hLm : L ≤ m) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (a b j : Fin d → ℤ)
    (ha : a ∈ cellIndex d (L - 2) (m - 2))
    (hb : b ∈ cellIndex d (c - 2) (L - 2)) (hj : j ∈ cellIndex d n (c - 2)) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let y := z' + triadicLatticePoint n j
    AEMeasurable (topObservationA M n e' obs m L c z z' y) M.P.toMeasure ∧
    AEMeasurable (topRemainderY M n e' obs m L c z z' y) M.P.toMeasure := by
  intro z z' y
  let μ := M.P.toMeasure
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let _ : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hz : z ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hzsub : cube z (L - 2) ⊆ cube (0 : Vec d) m := by
    simpa only [show L - 3 + 1 = L - 2 by omega] using observation_cube_subset (n := L - 3) (by omega) hz
  have hP := freshPairMatrix_measurable_band M 0 z m L hLm hzsub
  have hηlo : AEMeasurable (observationVector M n e' obs z' c y) μ :=
    (TwoLevel.measurable_startup_observation_of_inner M n c z' y e' obs hn
      (Set.mem_vadd_set.2 ⟨_, hj, rfl⟩) he').aemeasurable
  have hsub : cube z' (c - 2) ⊆ cube z L := by
    simpa only [show c - 3 + 1 = c - 2 by omega] using observation_cube_subset (n := c - 3)
      (by omega) (show z' ∈ cube z (L - 2) from Set.mem_vadd_set.2 ⟨_, hb, rfl⟩)
  have hT := freshPairMatrix_measurable_band M z z' L c hLc hsub
  have hT' := (hT.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
  have hP' := (hP.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
  have hPa : AEMeasurable (fun ω ↦ topFreshProduct M z z' m L c ω) μ :=
    (hT'.aestronglyMeasurable.mul hP'.aestronglyMeasurable).aemeasurable
  have ha' := tilt_aemeasurable_transpose_mulVec hPa hηlo
  have hηmid := (TwoLevel.measurable_startup_observation_of_inner M n L z y e' obs (by omega)
    ((Prelim.cube_subset_cube_iff (by omega : c - 2 ≤ L - 2) _ _).2 (by
      rw [show z' - z = triadicLatticePoint (c - 2) b from add_sub_cancel_left _ _]
      exact Prelim.latticePoint_margin (by omega) hb) (Set.mem_vadd_set.2 ⟨_, hj, rfl⟩)) he').aemeasurable (μ := μ)
  have hηtop := (TwoLevel.measurable_startup_observation_of_inner M n m 0 y e' obs (by omega)
    (by
      have hsmall := (Prelim.cube_subset_cube_iff (by omega : c - 2 ≤ L - 2) z' z).2 (by
        rw [show z' - z = triadicLatticePoint (c - 2) b from add_sub_cancel_left _ _]
        exact Prelim.latticePoint_margin (by omega) hb)
      exact (Prelim.cube_subset_cube_iff (by omega : L - 2 ≤ m - 2) z 0).2
        (by rw [sub_zero]; exact Prelim.latticePoint_margin (by omega) ha)
        (hsmall (Set.mem_vadd_set.2 ⟨_, hj, rfl⟩))) he').aemeasurable (μ := μ)
  have hρlo : AEMeasurable (pairObservationRemainder M n e' obs z z' L c y) μ :=
    hηmid.sub (tilt_aemeasurable_transpose_mulVec hT' hηlo)
  have hρhi : AEMeasurable (pairObservationRemainder M n e' obs 0 z m L y) μ :=
    hηtop.sub (tilt_aemeasurable_transpose_mulVec hP' hηmid)
  have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  have hY := (hnorm.comp_aemeasurable (tilt_aemeasurable_transpose_mulVec hP' hρlo)).add
    (hnorm.comp_aemeasurable hρhi)
  exact ⟨ha', hY⟩

end AZCondensed.Slopes
