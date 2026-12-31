module

public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.coarseSlope
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.TwoLevel.Window.Objects

/-! # The block matrices at real centres

The three matrices in §6.3, depend on the block cubes. Their values agree across all admissible
lattice representations of the centres.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel DivergenceFormProcess.Form

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The fresh matrix of a child with real centre `z`, extended by zero off the children. -/
@[expose] def bkobjT (M : ABKModel d) (m L : ℤ) (z : Vec d) : (ℤ → ShellField d) → Mat d := by
  classical
  exact if h : ∃! T, ∃ (n L' : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m), latticePt n i.1.1 = z ∧ T = blockFresh M hs i
    then h.exists.choose else 0

/-- The lagged factor at a pair of real centres, extended by zero off the pairs. -/
@[expose] def bkobjP (M : ABKModel d) (m L L' : ℤ) (zz : Vec d × Vec d) :
    (ℤ → ShellField d) → Mat d := by
  classical
  exact if h : ∃! P, ∃ (n : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m), (latticePt n i.1.1, latticePt n i.1.2) = zz ∧
          P = laggedFactor M hs i
    then h.exists.choose else 0

/-- The coarse slope at a pair of real centres, extended by zero off the pairs. -/
@[expose] def bkobjSig (M : ABKModel d) (m L L' : ℤ) (zz : Vec d × Vec d) :
    (ℤ → ShellField d) → Mat d := by
  classical
  exact if h : ∃! S, ∃ (n : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m), (latticePt n i.1.1, latticePt n i.1.2) = zz ∧
          S = coarseSlope M hs i
    then h.exists.choose else 0

variable {n n' L' L'' L m : ℤ}

private theorem freshMatrix_centre_congr (M : ABKModel d) {x y : Vec d} (hx : x = y)
    (s : ℤ) (g : ℕ) {D E : Set (Vec d)} (hDE : D = E)
    (hD : MeasurableSet D ∧ D ⊆ cube x s ∧ 0 < volume D)
    (hE : MeasurableSet E ∧ E ⊆ cube y s ∧ 0 < volume E) :
    freshMatrix M x s g D hD = freshMatrix M y s g E hE := by
  subst y
  subst E
  rfl

private theorem blockFresh_centre_congr (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ht : n' + 2 ≤ L'' ∧ L'' ≤ L ∧ L ≤ m) (j : pairIndex d n' L'' L m)
    (hz : latticePt n i.1.1 = latticePt n' j.1.1) :
    blockFresh M hs i = blockFresh M ht j := by
  unfold blockFresh
  exact freshMatrix_centre_congr M ((latticePt_zero _).trans (latticePt_zero _).symm)
    m _ (congrArg (fun z ↦ cube z (L - 2)) hz) _ _

/-- The real-centred fresh matrix agrees with AZ's at every admissible cell scale. -/
theorem bkobj_eq_blockFresh (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    bkobjT M m L (latticePt n i.1.1) = blockFresh M hs i := by
  classical
  unfold bkobjT
  split
  · rename_i h
    exact h.unique h.exists.choose_spec ⟨n, L', hs, i, rfl, rfl⟩
  · rename_i h
    exact (h ⟨_, ⟨n, L', hs, i, rfl, rfl⟩, by
      rintro _ ⟨k, K, ht, j, hz, rfl⟩
      exact blockFresh_centre_congr M ht j hs i hz⟩).elim

/-- The real-centred lagged factor agrees with AZ's at every admissible cell scale. -/
theorem bkobj_eq_laggedFactor (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    bkobjP M m L L' (latticePt n i.1.1, latticePt n i.1.2) = laggedFactor M hs i := by
  classical
  unfold bkobjP
  split
  · rename_i h
    exact h.unique h.exists.choose_spec ⟨n, hs, i, rfl, rfl⟩
  · rename_i h
    refine (h ⟨_, ⟨n, hs, i, rfl, rfl⟩, ?_⟩).elim
    rintro _ ⟨k, ht, j, hz, rfl⟩
    obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj hz
    have h := freshMatrix_centre_congr M hz₁ L (L - L').toNat
      (congrArg (fun z ↦ cube z (L' - 2)) hz₂)
      (subcube_subset_cube (by omega) ht.2.1 j.2.2)
      (subcube_subset_cube (by omega) hs.2.1 i.2.2)
    funext ω
    unfold laggedFactor
    rw [h, blockFresh_centre_congr M ht j hs i hz₁]

private theorem coarseSlope_centre_congr (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ht : n' + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (j : pairIndex d n' L' L m)
    (hz : latticePt n i.1.1 = latticePt n' j.1.1)
    (hz' : latticePt n i.1.2 = latticePt n' j.1.2) :
    coarseSlope M hs i = coarseSlope M ht j := by
  funext ω
  apply (eq_coarseSlope_iff M ht j ω _).2
  intro ξ
  rw [(eq_coarseSlope_iff M hs i ω _).1 rfl ξ]
  have hT := congrFun (blockFresh_centre_congr M hs i ht j hz) ω
  let := neZero_of_model M
  let slope (x y z : Vec d) (T : Mat d) (hyz : cube z L' ⊆ cube y L)
      (hxy : cube y L ⊆ cube x m) :=
    affineSlope (cube z L') (cube_isDomain z L')
      ((memLp_affine_sub hyz hxy (cube_isDomain z L').2.1 ξ (matVecMul (1 + T) ξ)
        (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube x m) (cube_isDomain x m)
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ξ 0))
        (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube y L) (cube_isDomain y L)
          (coeffField M.nu L ω)
          (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain y L).2.1)
          (matVecMul (1 + T) ξ) 0))).toLp _)
  have slope_congr {x y z x' y' z' : Vec d} {T T' : Mat d}
      (hyz : cube z L' ⊆ cube y L) (hxy : cube y L ⊆ cube x m)
      (hyz' : cube z' L' ⊆ cube y' L) (hxy' : cube y' L ⊆ cube x' m)
      (hx : x = x') (hy : y = y') (hz : z = z') (hT : T = T') :
      slope x y z T hyz hxy = slope x' y' z' T' hyz' hxy' := by
    subst x' y' z' T'
    rfl
  exact slope_congr (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    (subcube_subset_cube le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    (subcube_subset_cube le_rfl ht.2.1 j.2.2).2.1
    (subcube_subset_cube le_rfl ht.2.2 (by simpa using j.2.1)).2.1
    ((latticePt_zero _).trans (latticePt_zero _).symm) hz hz' hT

/-- The real-centred coarse slope agrees with AZ's at every admissible cell scale. -/
theorem bkobj_eq_coarseSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) = coarseSlope M hs i := by
  classical
  unfold bkobjSig
  split
  · rename_i h
    exact h.unique h.exists.choose_spec ⟨n, hs, i, rfl, rfl⟩
  · rename_i h
    refine (h ⟨_, ⟨n, hs, i, rfl, rfl⟩, ?_⟩).elim
    rintro _ ⟨k, ht, j, hz, rfl⟩
    exact coarseSlope_centre_congr M ht j hs i (congrArg Prod.fst hz) (congrArg Prod.snd hz)

end

end IntermittentField
