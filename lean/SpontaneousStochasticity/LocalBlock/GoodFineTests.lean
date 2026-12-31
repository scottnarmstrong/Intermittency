module

public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.Interfaces.Holderlocal
import SpontaneousStochasticity.LocalBlock.CoarseTests
import all SpontaneousStochasticity.LocalBlock.CellTests

/-! # The raw child tests imply the fine-window Hölder tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Section3.Cutoff
open Interfaces.Holderlocal Cellprob Holderlocal

private theorem localBlock_localHolderEllipticity_eq {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ) (m : ℤ)
    (y : Vec d) (W : Set (Vec d)) [CompactSpace (closure W)]
    (hW : openCube y ((3 : ℝ) ^ (m + 2)) ⊆ W) :
    let Q := originCube d (m + 2)
    letI : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
      (cutoff_isCompact_closure_openCubeSet Q)
    letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    localHolderEllipticity hP ν m y ω.1 (1 / 32) (.finite 1) =
      (effectiveDiffusivity P hP m ν).1 * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1)
        (cellCompactCoeffFamily Q ν (localBlock_parentSkew W (m + 2) y hW m false ω.1)))⁻¹ := by
  intro Q
  let : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
    (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let ω' := Gauge.translateOmegaReg y ω
  let κ : CellCompactSkew Q := ⟨localCutoff (openCubeSet Q) m ω'.1,
    localCutoff_skew (openCubeSet Q) m ω'⟩
  have he : κ = localBlock_parentSkew W (m + 2) y hW m false ω.1 := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    have hh := localBlock_parentSkew_apply_omegaReg hγ W (m + 2) y hW m false ω x
    have hκ := localCutoff_eq_abk_cutoff (openCubeSet Q) m (Gauge.cutoffSampleOfOmegaReg hγ ω') x
    exact hκ.trans hh.symm
  change _ * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1) (cellCompactCoeffFamily Q ν κ))⁻¹ = _
  rw [he]

/-- Every fine window selected by the child event satisfies both tests
consumed by the fine Hölder estimate on the regularity carrier. -/
theorem localBlock_goodChild_fineTests {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
    (Creg δ T : ℝ) (m k : ℤ) (hk : 2 ≤ k) (z : Vec d)
    (hgood : ω.1 ∈ localBlock_childGood hP ν Creg δ T m k hk z) :
    ∀ l ∈ localBlock_fineNeighbors m k z,
      let y : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
      localHolderEllipticity hP ν m y ω.1 (1 / 32) (.finite 1) ≤ T ∧
        holderTileDepthFactor hP ν Creg m y ω.1 ≤ 2 := by
  intro l hl y
  let W := openCube z ((3 : ℝ) ^ (m + k + 2))
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + k + 2) z)
  have hW : openCube y ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk z y ((localBlock_mem_fineNeighbors m k z l).mp hl)
  let F (i : localBlock_fineNeighbors m k z) :=
    let y' : Vec d := (3 : ℝ) ^ (m - 1) • fun j => (i.1 j : ℝ)
    let h := localBlock_fineNeighbor_window_subset m k hk z y'
      ((localBlock_mem_fineNeighbors m k z i.1).mp i.2)
    localBlock_goodEllipticitySet W (m + 2) y' h m ν (effectiveDiffusivity P hP m ν) T ∩
      {ω | holderTileDepthFactor hP ν Creg m y' ω ≤ 2}
  have hh : ω.1 ∈ ⋂ i, F i := hgood.2
  obtain ⟨hE, hD⟩ := Set.mem_iInter.mp hh ⟨l, hl⟩
  refine ⟨?_, hD⟩
  have hh : ω.1 ∈ localBlock_goodEllipticitySet W (m + 2) y hW m ν
      (effectiveDiffusivity P hP m ν) T := hE
  exact (localBlock_localHolderEllipticity_eq hP hγ ν ω m y W hW).trans_le (hh false).1

end SpontaneousStochasticity.LocalBlock
