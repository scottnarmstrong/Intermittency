module

public import SpontaneousStochasticity.LocalBlock.CellNeighbors
public import SpontaneousStochasticity.LocalBlock.CellTests
public import SpontaneousStochasticity.Holderlocal.TileDepth
import SpontaneousStochasticity.Holderlocal.InterfaceBridge
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common lower-shell event for the child estimates -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Holderlocal Interfaces.Holderlocal
open scoped ENNReal

private theorem localBlock_openCube_nonempty {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (openCube z r).Nonempty := by
  refine ⟨z, ?_⟩
  rw [Classical.openCube_eq_supBall z hr]
  exact Metric.mem_ball_self (half_pos hr)

/-- The three good-child tests in sections/05-contraction.tex:474–476.
The fine tests are imposed only on the fine windows whose small cubes
meet the child. Every coarse test uses the same raw child cutoff. -/
@[expose] noncomputable def localBlock_childGood {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) :
    Set (ShellSequence d) := by
  let W := openCube z ((3 : ℝ) ^ (m + k + 2))
  letI : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + k + 2) z)
  let s := effectiveDiffusivity P hP m ν
  let S := localBlock_fineNeighbors m k z
  let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let h (l : S) : openCube (y l.1) ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk z (y l.1)
      ((localBlock_mem_fineNeighbors m k z l.1).mp l.2)
  exact (localBlock_goodDefectSet W (m + k + 2) z le_rfl m ν s δ ∩
    localBlock_goodEllipticitySet W (m + k + 2) z le_rfl m ν s T) ∩
    ⋂ l : S, localBlock_goodEllipticitySet W (m + 2) (y l.1) (h l) m ν s T ∩
      {ω | holderTileDepthFactor hP ν Creg m (y l.1) ω ≤ 2}

/-- The whole child event is measurable in the raw lower-shell sigma
algebra of the child's parent window. -/
theorem localBlock_childGood_measurable {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1) (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) :
    @MeasurableSet _ (Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (m + k + 2))))
      (localBlock_childGood hP ν Creg δ T m k hk z) := by
  let W := openCube z ((3 : ℝ) ^ (m + k + 2))
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + k + 2) z)
  have hW : W.Nonempty := localBlock_openCube_nonempty z (by positivity)
  let s := effectiveDiffusivity P hP m ν
  let S := localBlock_fineNeighbors m k z
  let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let h (l : S) : openCube (y l.1) ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk z (y l.1)
      ((localBlock_mem_fineNeighbors m k z l.1).mp l.2)
  change MeasurableSet ((localBlock_goodDefectSet W (m + k + 2) z le_rfl m ν s δ ∩
    localBlock_goodEllipticitySet W (m + k + 2) z le_rfl m ν s T) ∩
    ⋂ l : S, localBlock_goodEllipticitySet W (m + 2) (y l.1) (h l) m ν s T ∩
      {ω | holderTileDepthFactor hP ν Creg m (y l.1) ω ≤ 2})
  have hcoarse := localBlock_goodCoarseSets_measurable W hW (m + k + 2) z le_rfl m ν s δ T
  refine (hcoarse.1.inter hcoarse.2).inter (MeasurableSet.iInter fun l => ?_)
  refine (localBlock_goodCoarseSets_measurable W hW (m + 2) (y l.1) (h l) m ν s δ T).2.inter ?_
  have hD := measurable_holderTileDepthFactor hP ν hC hβ m (y l.1)
  exact measurableSet_le (hD.mono (Shell.restrictionSigma_mono le_rfl (h l)) le_rfl)
    measurable_const

/-- The good depth clause is equivalent to passing every finite-depth
test in the tiling. The cutoff is the integer form of the source power
threshold. -/
theorem localBlock_holderTileDepthFactor_le_two_iff {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (hβ : 0 < Creg * Real.sqrt gamma)
    (m : ℤ) (z : Vec d) (ω : ShellSequence d) :
    let β := Creg * Real.sqrt gamma
    holderTileDepthFactor hP ν Creg m z ω ≤ 2 ↔
      ∀ l : HolderTiles d m,
        CutoffRegularity.localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z l) ω ≤
          (localBlock_depthCutoff β : ℕ∞) := by
  intro β
  unfold holderTileDepthFactor
  dsimp only
  rw [iSup_le_iff]
  apply forall_congr'
  intro l
  let N := CutoffRegularity.localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z l) ω
  change (if N = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * (N.toNat : ℝ)))) ≤ 2 ↔
    N ≤ (localBlock_depthCutoff β : ℕ∞)
  by_cases hN : N = ⊤
  · rw [ite_eq_left hN]
    have h₂ : ¬ (⊤ : ℝ≥0∞) ≤ 2 := by norm_num
    have hfin : ¬ (⊤ : ℕ∞) ≤ (localBlock_depthCutoff β : ℕ∞) := by simp
    rw [hN]
    exact iff_of_false h₂ hfin
  · rw [ite_eq_right hN, ← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    have hβ' : 0 < β := hβ
    rw [← localBlock_depthCutoff_iff hβ', ← ENat.natCast_toNat hN, ENat.natCast_le_natCast]
    simp

end SpontaneousStochasticity.LocalBlock
