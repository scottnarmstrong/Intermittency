module

public import SpontaneousStochasticity.LocalBlock.ChildGood
import SpontaneousStochasticity.LocalBlock.CoarseCovariance
import SpontaneousStochasticity.LocalBlock.NeighborTranslation
import SpontaneousStochasticity.Depth.Covariance

/-! # Translation covariance of the full good-child event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Frozen.Assumptions Holderlocal CutoffRegularity

private theorem localBlock_tests_translate_cubes {d : ℕ} [NeZero d]
    (r j : ℤ) (z y w : Vec d) (m : ℤ) (ν σ : {v : ℝ // 0 < v}) (δ T : ℝ)
    (h : openCube y ((3 : ℝ) ^ j) ⊆ openCube z ((3 : ℝ) ^ r))
    (h' : openCube (y + w) ((3 : ℝ) ^ j) ⊆ openCube (z + w) ((3 : ℝ) ^ r)) :
    let W := openCube z ((3 : ℝ) ^ r)
    let W' := openCube (z + w) ((3 : ℝ) ^ r)
    letI : CompactSpace (closure W) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure r z)
    letI : CompactSpace (closure W') := isCompact_iff_compactSpace.1
      (localDepth_isCompact_closure r (z + w))
    localBlock_goodDefectSet W' j (y + w) h' m ν σ δ =
      ShellField.translateSequence w ⁻¹' localBlock_goodDefectSet W j y h m ν σ δ ∧
    localBlock_goodEllipticitySet W' j (y + w) h' m ν σ T =
      ShellField.translateSequence w ⁻¹' localBlock_goodEllipticitySet W j y h m ν σ T := by
  intro W W'
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure r z)
  let cW' : CompactSpace (closure W') := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure r (z + w))
  let : CompactSpace (closure W') := cW'
  have he : (fun x => x + w) '' W = W' := localCutoff_translate_openCube _ _ _
  let V := (fun x => x + w) '' W
  let : CompactSpace (closure V) := by
    change CompactSpace (closure ((fun x => x + w) '' W))
    rw [he]
    exact cW'
  have hV : openCube (y + w) ((3 : ℝ) ^ j) ⊆ V := by
    change openCube (y + w) ((3 : ℝ) ^ j) ⊆ (fun x => x + w) '' W
    rwa [he]
  have heq (U : Set (Vec d)) [CompactSpace (closure U)]
      (hU : openCube (y + w) ((3 : ℝ) ^ j) ⊆ U) (hu : U = W') :
      localBlock_goodDefectSet U j (y + w) hU m ν σ δ =
        localBlock_goodDefectSet W' j (y + w) h' m ν σ δ ∧
      localBlock_goodEllipticitySet U j (y + w) hU m ν σ T =
        localBlock_goodEllipticitySet W' j (y + w) h' m ν σ T := by
    subst U
    exact ⟨rfl, rfl⟩
  obtain ⟨eD, eA⟩ := heq V hV he
  exact ⟨eD.symm.trans (localBlock_goodDefect_translate W w j y h hV m ν σ δ),
    eA.symm.trans (localBlock_goodEllipticity_translate W w j y h hV m ν σ T)⟩

/-- Translating the test center and shifting the sample give the same
tile depth factor, on the full carrier. -/
theorem localBlock_tileDepthFactor_translate {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (hC : 0 ≤ Creg) (m : ℤ)
    (z w : Vec d) (ω : ShellSequence d) :
    holderTileDepthFactor hP ν Creg m (z + w) ω =
      holderTileDepthFactor hP ν Creg m z (ShellField.translateSequence w ω) := by
  have hβ : 1 - Creg * Real.sqrt γ ≤ 1 := by
    linarith only [mul_nonneg hC (Real.sqrt_nonneg γ)]
  unfold holderTileDepthFactor
  have hc (l : HolderTiles d m) : holderTileCenter (z + w) l = holderTileCenter z l + w := by
    unfold holderTileCenter
    abel
  dsimp only
  simp_rw [hc, Depth.localCutoffDepth_translate hP ν hβ hC]

/-- The good-child event is the translate of the reference event under
shifts of the fine lattice. The statement includes the raw versions of
all three tests. -/
theorem localBlock_childGood_translate {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (hC : 0 ≤ Creg)
    (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) (v : Fin d → ℤ) :
    let w : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (v i : ℝ)
    localBlock_childGood hP ν Creg δ T m k hk (z + w) =
      ShellField.translateSequence w ⁻¹' localBlock_childGood hP ν Creg δ T m k hk z := by
  intro w
  let r := m + k + 2
  let W := openCube z ((3 : ℝ) ^ r)
  let W' := openCube (z + w) ((3 : ℝ) ^ r)
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure r z)
  let : CompactSpace (closure W') := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure r (z + w))
  let σ := effectiveDiffusivity P hP m ν
  obtain ⟨hD, hA⟩ := localBlock_tests_translate_cubes r r z z w m ν σ δ T le_rfl le_rfl
  let S := localBlock_fineNeighbors m k z
  let S' := localBlock_fineNeighbors m k (z + w)
  let y (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (a i : ℝ)
  let h (l : S) : openCube (y l.1) ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk z (y l.1)
      ((localBlock_mem_fineNeighbors m k z l.1).mp l.2)
  let h' (l : S') : openCube (y l.1) ((3 : ℝ) ^ (m + 2)) ⊆ W' :=
    localBlock_fineNeighbor_window_subset m k hk (z + w) (y l.1)
      ((localBlock_mem_fineNeighbors m k (z + w) l.1).mp l.2)
  have he : S' = S.map (Equiv.addRight v).toEmbedding :=
    localBlock_fineNeighbors_translate m k z v
  have hadd (l : S) : l.1 + v ∈ S' := by
    rw [he]
    exact Finset.mem_map.mpr ⟨l.1, l.2, rfl⟩
  let J (l : S) : S' := ⟨l.1 + v, hadd l⟩
  have hsurj : Function.Surjective J := by
    intro l
    have hh : l.1 ∈ S.map (Equiv.addRight v).toEmbedding := he ▸ l.2
    rw [Finset.mem_map] at hh
    obtain ⟨a, ha, e⟩ := hh
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  let F (a : S) := localBlock_goodEllipticitySet W (m + 2) (y a.1) (h a) m ν σ T ∩
    {ω | holderTileDepthFactor hP ν Creg m (y a.1) ω ≤ 2}
  let F' (a : S') := localBlock_goodEllipticitySet W' (m + 2) (y a.1) (h' a) m ν σ T ∩
    {ω | holderTileDepthFactor hP ν Creg m (y a.1) ω ≤ 2}
  have hF (a : S) : F' (J a) = ShellField.translateSequence w ⁻¹' F a := by
    have hy : y (J a).1 = y a.1 + w := localBlock_fineCenter_add _ _ _
    have ht := h' (J a)
    rw [hy] at ht
    have hE := (localBlock_tests_translate_cubes r (m + 2) z (y a.1) w m ν σ δ T (h a) ht).2
    have heq (q : Vec d) (hq : openCube q ((3 : ℝ) ^ (m + 2)) ⊆ W')
        (he : q = y a.1 + w) :
        localBlock_goodEllipticitySet W' (m + 2) q hq m ν σ T =
          localBlock_goodEllipticitySet W' (m + 2) (y a.1 + w) ht m ν σ T := by
      subst q
      rfl
    have hE' : localBlock_goodEllipticitySet W' (m + 2) (y (J a).1) (h' (J a)) m ν σ T =
        ShellField.translateSequence w ⁻¹' localBlock_goodEllipticitySet W (m + 2) (y a.1) (h a) m ν σ T :=
      (heq _ (h' (J a)) hy).trans hE
    ext ω
    simp only [F', F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      hE', hy, localBlock_tileDepthFactor_translate hP ν Creg hC]
  ext ω
  change ω ∈ (localBlock_goodDefectSet W' r (z + w) le_rfl m ν σ δ ∩
    localBlock_goodEllipticitySet W' r (z + w) le_rfl m ν σ T) ∩ ⋂ a : S', F' a ↔
      ShellField.translateSequence w ω ∈ (localBlock_goodDefectSet W r z le_rfl m ν σ δ ∩
        localBlock_goodEllipticitySet W r z le_rfl m ν σ T) ∩ ⋂ a : S, F a
  rw [hD, hA]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
  apply and_congr_right
  intro _
  constructor
  · intro hn a
    have hh := hn (J a)
    rwa [hF] at hh
  · intro hn b
    obtain ⟨a, rfl⟩ := hsurj b
    rw [hF]
    exact hn a

end SpontaneousStochasticity.LocalBlock
