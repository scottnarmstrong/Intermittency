module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Pullback.Environment
public import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import AnomalousScaling.Prelim.Count.PathLaw
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.Base.CutoffError

/-! # The ABK coefficient-error carrier for a translated AZ count path -/

public section

open Homogenization
open Algsuperdiff.Section3 Cutoff Algsuperdiff.Section4.Support

namespace AnomalousScaling.Readout

/-- At each marked-path center, the AZ error is the ABK flux-corrected error of the
sample pulled back to that cube. Both errors use the diffusivity of the testing scale. -/
theorem pathError_eq_fluxCorrectedError {d : ℕ} [NeZero d] (M : ABKModel d)
    (T : Finset ℤ) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (η : CutoffSample d) (x : Vec d) (l m : ℤ) :
    pathError M.nu (sigmaBar M) T R η.1 x l m =
      fluxCorrectedError M m l (1 / 32)
        (translateCutoffSample (pathCentre T l x)
          ⟨envPull R 0 η.1, (lowerTailGood_envPull_iff hR 0 η.1).2 η.2⟩) := by
  rw [pathError_rotation_pullback hR]
  let ω := envPull R 0 η.1
  let c := pathCentre T l x
  have he : (fun y ↦ coeffField M.nu m ω y - coeffField M.nu l ω y) =
      fun y ↦ cutoffSum m ω y - cutoffSum l ω y := by
    funext y
    rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω l m y, add_sub_cancel_left]
    rfl
  unfold pathError
  rw [compare_rotCube_one]
  change homogErrorS (1 / 32) 1 c l
    (fun y ↦ coeffField M.nu m ω y -
      volumeAverageMat (cube c l) (fun z ↦ coeffField M.nu m ω z - coeffField M.nu l ω z))
    (sigmaBar M l) = _
  rw [he]
  exact Weighted.homogErrorS_cutoff_sub_average_eq M m l c
    ⟨ω, (lowerTailGood_envPull_iff hR 0 η.1).2 η.2⟩ _

end AnomalousScaling.Readout
