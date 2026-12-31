module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.latticeAverage
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Prelim.Grid.Partition
public import Mathlib.LinearAlgebra.UnitaryGroup
import AZCondensed.Local.OneCube.AtomPartition
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-! # The partition error in the one-cube comparison -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support
open scoped Pointwise

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

/-- The maximum of the error at the partition scale in the one-cube comparison. -/
@[expose] noncomputable def _root_.AZCondensed.partitionErrorMax (z : Vec d) (n c : ℤ) (_hc : c ≤ n)
    (a : CoeffField d) (σ : ℝ) : ℝ :=
  ⨆ i : {i // i ∈ cellIndex d c n},
    homogenizationError (z + (3 : ℝ) ^ c • fun j ↦ (i.1 j : ℝ)) c (1 / 16) a σ

private theorem indices_card_ne_zero {c n : ℤ} (hc : c ≤ n) :
    (cellIndex d c n).ncard ≠ 0 := by
  rw [ncard_cellIndex hc]
  positivity

theorem partitionError_ge {c n : ℤ} (hc : c ≤ n)
    (z : Vec d) (a : CoeffField d) (σ : ℝ) (i : Fin d → ℤ)
    (hi : i ∈ cellIndex d c n) :
    homogenizationError (z + triadicLatticePoint c i) c (1 / 16) a σ ≤
      partitionErrorMax z n c hc a σ := by
  let : Finite (cellIndex d c n) := (Set.finite_of_ncard_ne_zero (indices_card_ne_zero hc)).to_subtype
  let f : cellIndex d c n → ℝ := fun j ↦
    homogenizationError (z + triadicLatticePoint c j.1) c (1 / 16) a σ
  exact le_ciSup (f := f) (Set.finite_range f).bddAbove ⟨i, hi⟩

private theorem partitionError_nonneg {c n : ℤ} (hc : c ≤ n)
    (z : Vec d) (a : CoeffField d) (σ : ℝ) : 0 ≤ partitionErrorMax z n c hc a σ := by
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (indices_card_ne_zero (d := d) hc)
  exact (Real.sqrt_nonneg _).trans (partitionError_ge hc z a σ i hi)

private theorem child_subset {c n : ℤ} (hc : c ≤ n) (z : Vec d)
    {i : Fin d → ℤ} (hi : i ∈ cellIndex d c n) :
    cube (z + triadicLatticePoint c i) c ⊆ cube z n := by
  apply (cube_subset_cube_iff hc _ _).2
  rw [add_sub_cancel_left]
  exact latticePoint_margin hc hi

private theorem center_mem_cube (z : Vec d) (n : ℤ) : z ∈ cube z n := by
  rw [mem_cube_iff_coord]
  intro j
  rw [sub_self, abs_zero]
  positivity

private theorem grid_fine_parent {l c n : ℤ} (hlc : l ≤ c) (hcn : c ≤ n)
    {i : Fin d → ℤ} (hi : i ∈ cellIndex d l n) :
    ∃ j ∈ cellIndex d c n, ∃ k ∈ cellIndex d l c,
      triadicLatticePoint l i = triadicLatticePoint c j + triadicLatticePoint l k := by
  have h := (cube_grid_partition (d := d) hlc hcn 0 (1 : Matrix.orthogonalGroup (Fin d) ℝ)).1
  have hm (x : Vec d) : matVecMul (1 : Mat d) x = x := Matrix.one_mulVec x
  have hr (x : Vec d) (j : ℤ) : rotCube (1 : Mat d) x j = cube x j := by
    unfold rotCube
    simp_rw [hm]
    exact Set.image_id _
  change Set.range (fun b ↦ matVecMul (1 : Mat d) (0 + triadicLatticePoint l b)) ∩
    rotCube 1 0 n = ⋃ j ∈ cellIndex d c n,
      Set.range (fun b ↦ matVecMul (1 : Mat d) (0 + triadicLatticePoint l b)) ∩
        rotCube 1 (0 + triadicLatticePoint c j) c at h
  simp only [hm, zero_add, hr] at h
  have hsub := child_subset (hlc.trans hcn) (0 : Vec d) hi
  rw [zero_add] at hsub
  have hmem : triadicLatticePoint l i ∈
      Set.range (triadicLatticePoint (d := d) l) ∩ cube 0 n :=
    ⟨⟨i, rfl⟩, hsub (center_mem_cube (triadicLatticePoint l i) l)⟩
  rw [h] at hmem
  obtain ⟨j, hj, _, hj'⟩ := Set.mem_iUnion₂.1 hmem
  have hs : triadicLatticePoint l i ∈ Set.range (fun k : Fin d → ℤ ↦
      triadicLatticePoint c j + triadicLatticePoint l k) := by
    rw [range_latticePoint_add_eq hlc]
    exact ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := hs
  refine ⟨j, hj, k, ?_, hk.symm⟩
  change triadicLatticePoint l k ∈ openCubeSet (originCube d c)
  rw [← hk, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hj'
  exact hj'

/-- Equation (3.46). The largest error at the truncated partition scale on a subcube is bounded by
the parent partition error with the inheritance factor. -/
theorem partitionError_subcube_le_of_inputs
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (z : Vec d) (n c l : ℤ) (hcn : c ≤ n) (hln : l ≤ n)
    (i : Fin d → ℤ) (hi : i ∈ cellIndex d l n)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z n) a)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) :
    partitionErrorMax (z + triadicLatticePoint l i) l (min c l) (min_le_right _ _) a σ ≤
      (3 : ℝ) ^ ((max (c - l) 0 : ℤ) / (16 : ℝ)) * partitionErrorMax z n c hcn a σ := by
  classical
  unfold partitionErrorMax
  by_cases hcl : c ≤ l
  · rw [min_eq_left hcl, max_eq_right (sub_nonpos.mpr hcl)]
    norm_num
    let : Nonempty (cellIndex d c l) :=
      (Set.nonempty_coe_sort.2 (Set.nonempty_of_ncard_ne_zero (indices_card_ne_zero hcl)))
    apply ciSup_le
    intro k
    have hr : triadicLatticePoint l i + triadicLatticePoint c k.1 ∈
        Set.range (triadicLatticePoint (d := d) c) := by
      rw [← range_latticePoint_add_eq hcl i]
      exact ⟨k.1, rfl⟩
    obtain ⟨j, hj⟩ := hr
    have hjm : j ∈ cellIndex d c n := by
      change triadicLatticePoint c j ∈ openCubeSet (originCube d n)
      have hsub := child_subset hln (0 : Vec d) hi
      rw [zero_add] at hsub
      have h := hsub ((child_subset hcl (triadicLatticePoint l i) k.2) (center_mem_cube _ c))
      rw [hj]
      rw [cube, zero_vadd] at h
      exact h
    change homogenizationError (z + triadicLatticePoint l i + triadicLatticePoint c k.1)
      c (1 / 16) a σ ≤ partitionErrorMax z n c hcn a σ
    rw [add_assoc, ← hj]
    exact partitionError_ge hcn z a σ j hjm
  · have hlc : l ≤ c := le_of_lt (lt_of_not_ge hcl)
    rw [min_eq_right hlc, max_eq_left (sub_nonneg.mpr hlc)]
    obtain ⟨j, hj, k, hk, hijk⟩ := grid_fine_parent hlc hcn hi
    let y := z + triadicLatticePoint c j
    have hsub := child_subset hcn z hj
    have hμ : volume.restrict (cube y c) ≤ volume.restrict (cube z n) :=
      Measure.restrict_mono hsub le_rfl
    have hay : IsUniformlyElliptic (cube y c) a := by
      obtain ⟨lam, hlam, hae⟩ := ha.2
      exact ⟨fun p q ↦ (ha.1 p q).mono_measure hμ, lam, hlam, ae_mono hμ hae⟩
    have hsy := ae_mono hμ hs
    have hbound := (e_local_inherit y c l hlc k hk a hay ν σ (1 / 16) (1 / 16)
      hν hσ (by norm_num) le_rfl hsy).2.2
    change homogenizationError (y + triadicLatticePoint l k) l (1 / 16) a σ ≤ _ at hbound
    rw [show y + triadicLatticePoint l k = z + triadicLatticePoint l i by
      rw [hijk, ← add_assoc]] at hbound
    let : Nonempty (cellIndex d l l) :=
      Set.nonempty_coe_sort.2 (Set.nonempty_of_ncard_ne_zero (indices_card_ne_zero le_rfl))
    apply ciSup_le
    intro r
    have hmargin := latticePoint_margin (d := d) le_rfl r.2
    rw [sub_self] at hmargin
    have hz : triadicLatticePoint l r.1 = 0 := norm_eq_zero.mp
      (le_antisymm (by linarith only [hmargin]) (norm_nonneg _))
    change homogenizationError (z + triadicLatticePoint l i + triadicLatticePoint l r.1)
      l (1 / 16) a σ ≤ _
    rw [hz, add_zero]
    refine hbound.trans ?_
    have he : (1 / 16 : ℝ) * ((c - l : ℤ) : ℝ) = ((c - l : ℤ) : ℝ) / 16 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (partitionError_ge hcn z a σ j hj) (by positivity)

/-- Equation (3.44). The atom is bounded by the partition average of the atoms and by the square of
the maximum partition error. -/
theorem atom_le_partition_average_le_partitionErrorMax_sq_of_inputs
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (e_local_inherit : ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
      (_hs : 0 < s) (_hst : s ≤ t)
      (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
      let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
      Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
        homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
        homogenizationError y l s a σ ≤
          (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (z : Vec d) (n c : ℤ) (hc : c ≤ n) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z n) a)
    (ν : ℝ) (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) :
    homogenizationAtom (cube z n) a 1 ≤
        latticeAverage z c n (fun y ↦ homogenizationAtom (cube y c) a 1) ∧
      latticeAverage z c n (fun y ↦ homogenizationAtom (cube y c) a 1) ≤
        partitionErrorMax z n c hc a 1 ^ 2 := by
  classical
  refine ⟨atom_le_latticeAverage_of_partition e_atom_partition z n c hc a ha ν 1 hν one_pos hs, ?_⟩
  have hf := Set.finite_of_ncard_ne_zero (indices_card_ne_zero (d := d) hc)
  let f := fun i : Fin d → ℤ ↦ homogenizationAtom (cube (z + triadicLatticePoint c i) c) a 1
  let B := partitionErrorMax z n c hc a 1
  have hp : (0 : ℝ) < (cellIndex d c n).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero (indices_card_ne_zero (d := d) hc)
  change (∑ᶠ i ∈ cellIndex d c n, f i) / ↑(cellIndex d c n).ncard ≤ B ^ 2
  rw [finsum_cond_eq_sum_of_cond_iff f (t := hf.toFinset)
    (fun {_} _ ↦ hf.mem_toFinset.symm)]
  apply (div_le_iff₀ hp).2
  rw [Set.ncard_eq_toFinset_card _ hf, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  have hmem := hf.mem_toFinset.1 hi
  have h := (e_local_inherit z n c hc i hmem a ha ν 1 (1 / 16) (1 / 16)
    hν one_pos (by norm_num) le_rfl hs).1.trans (partitionError_ge hc z a 1 i hmem)
  exact (Real.sqrt_le_left (partitionError_nonneg hc z a 1)).1 h

end AZCondensed.Local.OneCube
