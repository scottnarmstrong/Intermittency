module

public import SpontaneousStochasticity.LocalBlock.ParentGood
import all SpontaneousStochasticity.LocalBlock.ChildCovariance

/-! # Translation covariance of the full good-parent event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions

/-- Translating the parent and its finite child list by a fine-lattice
vector is exactly the raw sample action on the good-parent event. -/
theorem localBlock_parentGood_translate {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (hC : 0 ≤ Creg)
    (m k : ℤ) (hk : 2 ≤ k) (n2 : ℤ) (z : Vec d) (v : Fin d → ℤ) (Z : Finset (Vec d)) :
    let w : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (v i : ℝ)
    localBlock_parentGood hP ν Creg δ T m k hk n2 (z + w) (Z.image (· + w)) =
      ShellField.translateSequence w ⁻¹' localBlock_parentGood hP ν Creg δ T m k hk n2 z Z := by
  intro w
  let W := openCube z ((3 : ℝ) ^ (n2 + 3))
  let W' := openCube (z + w) ((3 : ℝ) ^ (n2 + 3))
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n2 + 3) z)
  let : CompactSpace (closure W') := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n2 + 3) (z + w))
  let σ := effectiveDiffusivity P hP m ν
  let D := localBlock_goodDefectSet W (n2 + 1) z (localBlock_parent_inner_window z n2) m ν σ δ
  let D' := localBlock_goodDefectSet W' (n2 + 1) (z + w)
    (localBlock_parent_inner_window (z + w) n2) m ν σ δ
  let A := localBlock_goodEllipticitySet W (n2 + 3) z le_rfl m ν σ T
  let A' := localBlock_goodEllipticitySet W' (n2 + 3) (z + w) le_rfl m ν σ T
  have hD : D' = ShellField.translateSequence w ⁻¹' D :=
    (localBlock_tests_translate_cubes (n2 + 3) (n2 + 1) z z w m ν σ δ T
      (localBlock_parent_inner_window z n2) (localBlock_parent_inner_window (z + w) n2)).1
  have hA : A' = ShellField.translateSequence w ⁻¹' A :=
    (localBlock_tests_translate_cubes (n2 + 3) (n2 + 3) z z w m ν σ δ T le_rfl le_rfl).2
  let E (y : Vec d) := localBlock_childGood hP ν Creg δ T m k hk y
  have hE (y : Vec d) : E (y + w) = ShellField.translateSequence w ⁻¹' E y :=
    localBlock_childGood_translate hP ν Creg δ T hC m k hk y v
  ext ω
  change ω ∈ (D' ∩ A') ∩ (⋂ y ∈ Z.image (· + w), E y) ↔
    ShellField.translateSequence w ω ∈ (D ∩ A) ∩ ⋂ y ∈ Z, E y
  rw [hD, hA]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  apply and_congr_right
  intro _
  constructor
  · intro hn y hy
    have hh := hn (y + w) (Finset.mem_image_of_mem _ hy)
    rwa [hE] at hh
  · intro hn y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hE]
    exact hn x hx

end SpontaneousStochasticity.LocalBlock
