module

public import SpontaneousStochasticity.LocalBlock.CellTests
import all SpontaneousStochasticity.LocalBlock.CoarseTests
import all SpontaneousStochasticity.LocalBlock.CellTests
import SpontaneousStochasticity.Shell.Actions

/-! # Translation covariance of the raw coarse tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Frozen.Assumptions

/-- Translating the parent and test window and shifting the sample give
the same centered compact coefficient, including on the exceptional
part of the raw sample space. -/
theorem localBlock_parentSkew_translate {d : ℕ} (W : Set (Vec d))
    [CompactSpace (closure W)] (w : Vec d)
    [CompactSpace (closure ((fun x => x + w) '' W))]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (hW' : openCube (z + w) ((3 : ℝ) ^ j) ⊆ (fun x => x + w) '' W)
    (m : ℤ) (adjoint : Bool) (ω : ShellSequence d) :
    localBlock_parentSkew ((fun x => x + w) '' W) j (z + w) hW' m adjoint ω =
      localBlock_parentSkew W j z hW m adjoint (ShellField.translateSequence w ω) := by
  let V := (fun x => x + w) '' W
  let Z := closure (openCubeSet (originCube d j))
  have h (x : Z) : localCutoff V m ω (localBlock_closureTranslation V j (z + w) hW' x) =
      localCutoff W m (ShellField.translateSequence w ω) (localBlock_closureTranslation W j z hW x) := by
    have hh := localCutoff_translate W w m ω (localBlock_closureTranslation W j z hW x)
    have hx : localCutoffTranslateClosure W w (localBlock_closureTranslation W j z hW x) =
        localBlock_closureTranslation V j (z + w) hW' x := by
      apply Subtype.ext
      change x.1 + z + w = x.1 + (z + w)
      exact add_assoc _ _ _
    rwa [hx] at hh
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  cases adjoint
  · exact h x
  · exact congrArg Neg.neg (h x)

/-- Defect tests commute with translation of the raw shell sample. -/
theorem localBlock_goodDefect_translate {d : ℕ} [NeZero d] (W : Set (Vec d))
    [CompactSpace (closure W)] (w : Vec d)
    [CompactSpace (closure ((fun x => x + w) '' W))]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (hW' : openCube (z + w) ((3 : ℝ) ^ j) ⊆ (fun x => x + w) '' W)
    (m : ℤ) (ν σ : {v : ℝ // 0 < v}) (δ : ℝ) :
    localBlock_goodDefectSet ((fun x => x + w) '' W) j (z + w) hW' m ν σ δ =
      ShellField.translateSequence w ⁻¹' localBlock_goodDefectSet W j z hW m ν σ δ := by
  ext ω
  simp only [localBlock_goodDefectSet, Set.mem_ofPred_eq, Set.mem_preimage,
    localBlock_parentSkew_translate W w j z hW hW' m false ω]

/-- Both normalized ellipticity tests in both signs commute with
translation of the raw shell sample. -/
theorem localBlock_goodEllipticity_translate {d : ℕ} [NeZero d] (W : Set (Vec d))
    [CompactSpace (closure W)] (w : Vec d)
    [CompactSpace (closure ((fun x => x + w) '' W))]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (hW' : openCube (z + w) ((3 : ℝ) ^ j) ⊆ (fun x => x + w) '' W)
    (m : ℤ) (ν σ : {v : ℝ // 0 < v}) (T : ℝ) :
    localBlock_goodEllipticitySet ((fun x => x + w) '' W) j (z + w) hW' m ν σ T =
      ShellField.translateSequence w ⁻¹' localBlock_goodEllipticitySet W j z hW m ν σ T := by
  ext ω
  simp only [localBlock_goodEllipticitySet, Set.mem_ofPred_eq, Set.mem_preimage,
    localBlock_parentSkew_translate W w j z hW hW' m _ ω]

end SpontaneousStochasticity.LocalBlock
