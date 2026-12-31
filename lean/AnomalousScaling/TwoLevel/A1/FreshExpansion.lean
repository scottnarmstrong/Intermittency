module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Prelim.Shared.ShellSigma

/-!
# Degree-zero expansions for the upper band

Every fresh shell is above the scale of a child root or a configuration
root. Thus nonnegative fresh-band variables have the degree-zero expansion
of AZ 09:394 at these roots.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The completed fresh band lies in the outside σ-algebra of each root of scale at most (L). -/
theorem sigmaIoc_le_outsideSigma (M : ABKModel d) (V : Window d) {L m : ℤ}
    (hV : V.scale ≤ L) : sigmaIoc M L m ≤ outsideSigma M V := by
  refine (le_trans ?_ (show sigmaGT M V.scale ≤ outsideSigma M V from le_sup_left))
  let C (k : ℤ) := MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance
  have hC : (⨆ k ∈ Set.Ioc L m, C k) ≤ ⨆ k > V.scale, C k := by
    refine iSup₂_le fun k hk ↦ ?_
    exact le_iSup_of_le k (le_iSup_of_le (hV.trans_lt hk.1) le_rfl)
  exact sup_le_sup_right hC _

end AnomalousScaling.TwoLevel
