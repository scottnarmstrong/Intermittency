module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Gridholder.ABK

/-! # Agreement of the local block cutoff with the regular sample -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Homogenization
open Interfaces.Energygood

/-- On the enlarged cube the closed-cube extension agrees with the local
cutoff itself. -/
theorem blockLocalSkew_eq_localCutoff {d : ℕ} (m : ℤ)
    (ω : ShellSequence d) {x : Vec d}
    (hx : x ∈ openCube 0 ((3 : ℝ) ^ (m + 3))) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
    let : CompactSpace (closure Q) := Pairing.compactSpace_pairingCubeClosure 0 (m + 3)
    (blockLocalSkew m ω).1 x = CoarseObservables.localCutoff Q m ω ⟨x, subset_closure hx⟩ := by
  have hx' : x ∈ cubeSetAt 0 (m + 3) := by
    rwa [Gridholder.gridholder_cubeSetAt_eq_openCube]
  intro Q hQ
  change CoarseObservables.localCutoff Q m ω ⟨clampTo 0 (m + 3) x, _⟩ =
    CoarseObservables.localCutoff Q m ω ⟨x, subset_closure hx⟩
  exact congrArg (CoarseObservables.localCutoff Q m ω)
    (Subtype.ext (clampTo_eq_self (cubeSetAt_subset_closedCubeAt _ _ hx')))

/-- On the regular event the local base skew in the good-event test is the
restriction of the full retained cutoff, as in sections/06-rate.tex:113. -/
theorem blockLocalSkew_eq_retained {d : ℕ} {gamma : ℝ} (hg : 0 < gamma) (m : ℤ)
    {ω : ShellSequence d} (hω : ω ∈ OmegaReg d gamma) {x : Vec d}
    (hx : x ∈ openCube 0 ((3 : ℝ) ^ (m + 3))) :
    (blockLocalSkew m ω).1 x = Blocks.retainedShellSum m ∅ ∅ ω x := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
  let : CompactSpace (closure Q) := Pairing.compactSpace_pairingCubeClosure 0 (m + 3)
  let j : OmegaReg d gamma := ⟨ω, hω⟩
  let y : closure Q := ⟨x, subset_closure hx⟩
  calc
    _ = CoarseObservables.localCutoff Q m ω y := blockLocalSkew_eq_localCutoff m ω hx
    _ = Algsuperdiff.Section3.Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hg j) x :=
      CoarseObservables.localCutoff_eq_abk_cutoff Q m (Gauge.cutoffSampleOfOmegaReg hg j) y
    _ = _ := (Blocks.retainedShellSum_eq_abk_cutoff hg j m x).symm

end SpontaneousStochasticity.Energygood
