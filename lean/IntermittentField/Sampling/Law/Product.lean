module

public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
import IntermittentField.Sampling.Law.Kernel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Finite.Lemmas

/-! Marginalization of the product law by summing out leaves. -/

public section

open ProbabilityTheory
open scoped ENNReal

namespace IntermittentField.SamplingTree

variable {d V : ℕ}

private abbrev Cells (d V : ℕ) := Fin V → Fin d → ℤ

/-- An inactive coordinate is held at zero, so every partial product is still summed over the
same type of configurations. -/
private noncomputable def mass (S : SamplingTree d V) (A : Finset (Fin V))
    (q : Cells d V) : ℝ≥0∞ :=
  open Classical in
  ∏ w, if w ∈ A then S.kernel q w else if q w = 0 then 1 else 0

private theorem sum_split (v : Fin V) (f : Cells d V → ℝ≥0∞) :
    (∑' q, f q) = ∑' r : ({w : Fin V // w ≠ v} → Fin d → ℤ),
      ∑' z, f ((Equiv.funSplitAt v _).symm (z, r)) := by
  rw [← (Equiv.funSplitAt v (Fin d → ℤ)).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]

private theorem split_update (v : Fin V) (r : {w : Fin V // w ≠ v} → Fin d → ℤ)
    (z z' : Fin d → ℤ) :
    Function.update ((Equiv.funSplitAt v _).symm (z, r)) v z' =
      (Equiv.funSplitAt v _).symm (z', r) := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [Function.update_self, Equiv.funSplitAt_symm_apply, dite_true]
  · simp only [Function.update_of_ne hw, Equiv.funSplitAt_symm_apply, dite_eq_right hw]

private theorem mass_erase (S : SamplingTree d V) (A : Finset (Fin V)) (v : Fin V)
    (hv : v ∈ A) (hleaf : ∀ w ∈ A.erase v, S.parent w ≠ v) (g : Cells d V → ℝ≥0∞) :
    (∑' q, g q * mass S A q) =
      ∑' q, (∑' z, g (Function.update q v z) * S.kernel (Function.update q v z) v) *
        mass S (A.erase v) q := by
  classical
  rw [sum_split v, sum_split v]
  refine tsum_congr fun r ↦ ?_
  let q (z : Fin d → ℤ) : Cells d V := (Equiv.funSplitAt v _).symm (z, r)
  let rest : ℝ≥0∞ := ∏ w ∈ Finset.univ.erase v,
    if w ∈ A then S.kernel (q 0) w else if q 0 w = 0 then 1 else 0
  have hrest (z : Fin d → ℤ) (B : Finset (Fin V))
      (hB : ∀ w, w ≠ v → (w ∈ B ↔ w ∈ A)) :
      (∏ w ∈ Finset.univ.erase v,
        if w ∈ B then S.kernel (q z) w else if q z w = 0 then 1 else 0) = rest := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv := (Finset.mem_erase.mp hw).1
    have hq (u : Fin V) (hu : u ≠ v) : q z u = q 0 u := by
      simp only [q, Equiv.funSplitAt_symm_apply, dite_eq_right hu]
    by_cases hwA : w ∈ A
    · simp only [ite_eq_left hwA, ite_eq_left ((hB w hwv).2 hwA)]
      exact S.samplingKernel_congr w (hq w hwv) (hq _ (hleaf w (Finset.mem_erase.mpr ⟨hwv, hwA⟩)))
    · simp only [ite_eq_right hwA, ite_eq_right (fun h ↦ hwA ((hB w hwv).1 h)), hq w hwv]
  have hmass (z : Fin d → ℤ) : mass S A (q z) = S.kernel (q z) v * rest := by
    rw [mass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ite_eq_left hv,
      hrest z A (fun _ _ ↦ Iff.rfl)]
  have he (z : Fin d → ℤ) : mass S (A.erase v) (q z) = (if z = 0 then 1 else 0) * rest := by
    rw [mass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ite_eq_right (Finset.notMem_erase v A), hrest z (A.erase v)
        (fun w hw ↦ ⟨fun h ↦ (Finset.mem_erase.mp h).2,
          fun h ↦ Finset.mem_erase.mpr ⟨hw, h⟩⟩)]
    simp only [q, Equiv.funSplitAt_symm_apply, dite_true]
  change (∑' z, g (q z) * mass S A (q z)) =
    ∑' z, (∑' z', g (Function.update (q z) v z') * S.kernel (Function.update (q z) v z') v) *
      mass S (A.erase v) (q z)
  simp only [hmass, he]
  calc
    _ = (∑' z, g (q z) * S.kernel (q z) v) * rest := by
      simp only [← mul_assoc, ENNReal.tsum_mul_right]
    _ = _ := by
      symm
      rw [tsum_eq_single (0 : Fin d → ℤ)]
      · simp only [q, split_update, ite_true, one_mul]
      · intro z hz
        simp only [ite_eq_right hz, zero_mul, mul_zero]

private theorem mass_restrict (S : SamplingTree d V)
    (A B : Finset (Fin V)) (hBA : B ⊆ A)
    (hA : ∀ w ∈ A, S.parent w ∈ A) (hB : ∀ w ∈ B, S.parent w ∈ B)
    (g : Cells d V → ℝ≥0∞)
    (hg : ∀ v ∉ B, ∀ q z, g (Function.update q v z) = g q) :
    (∑' q, g q * mass S A q) = ∑' q, g q * mass S B q := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hAB : A ⊆ B
    · rw [Finset.Subset.antisymm hAB hBA]
    have hne : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAB
    obtain ⟨v, hv, hmin⟩ :=
      Set.exists_min_image (↑(A \ B) : Set (Fin V)) S.scale (A \ B).finite_toSet hne
    obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
    have hleaf (w : Fin V) (hw : w ∈ A.erase v) : S.parent w ≠ v := by
      intro hp
      have hwv := (Finset.mem_erase.mp hw).1
      have hwA := (Finset.mem_erase.mp hw).2
      have hwB : w ∉ B := fun h ↦ hvB (hp ▸ hB w h)
      have hwr : w ≠ S.root := by
        intro h
        subst w
        rw [S.parent_root] at hp
        exact hwv hp
      have hlt := S.scale_lt w hwr
      rw [hp] at hlt
      exact (not_lt_of_ge (hmin w (Finset.mem_sdiff.mpr ⟨hwA, hwB⟩))) hlt
    rw [mass_erase S A v hvA hleaf]
    simp only [hg v hvB, ENNReal.tsum_mul_left, S.samplingKernel_tsum_update, mul_one]
    exact ih (A.erase v) (Finset.erase_ssubset hvA)
      (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvB (h ▸ hw), hBA hw⟩)
      (fun w hw ↦ Finset.mem_erase.mpr ⟨hleaf w hw, hA w (Finset.mem_erase.mp hw).2⟩)

private theorem mass_univ (S : SamplingTree d V) (q : Cells d V) :
    mass S Finset.univ q = ∏ w, S.kernel q w := by
  simp only [mass, Finset.mem_univ, ite_true]

/-- The product of all vertex kernels has total mass one. -/
theorem samplingKernel_product_tsum (S : SamplingTree d V) :
    (∑' q, ∏ w, S.kernel q w) = 1 := by
  classical
  have h := mass_restrict S Finset.univ ∅ (Finset.empty_subset _)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
    (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl)
  simp only [mass_univ, one_mul] at h
  rw [h, tsum_eq_single (0 : Cells d V)]
  · simp only [mass, Finset.notMem_empty, ite_false, Pi.zero_apply, ite_true, Finset.prod_const_one]
  · intro q hq
    have hw : ∃ w, q w ≠ 0 := by
      by_contra! h
      exact hq (funext h)
    obtain ⟨w, hw⟩ := hw
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp only [Finset.notMem_empty,
      ite_false, ite_eq_right hw])

/-- The joint marginal of the root and a nonroot vertex is obtained by evaluating that
vertex's kernel at its specified cell and averaging against the law of the other cells. -/
theorem samplingKernel_joint_tsum (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ))
    (hπ : S.IsSamplingLaw π) (v : Fin V) (hv : v ≠ S.root) (q₀ c : Fin d → ℤ) :
    (∑' q, if q S.root = q₀ ∧ q v = c then π q else 0) =
      ∑' q, if q S.root = q₀ then S.kernel (Function.update q v c) v * π q else 0 := by
  classical
  let A := Finset.univ.filter fun w ↦ S.scale v < S.scale w ∨ w = v ∨ w = S.root
  have hmem {w : Fin V} : w ∈ A ↔ S.scale v < S.scale w ∨ w = v ∨ w = S.root := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hvA : v ∈ A := hmem.mpr (Or.inr (Or.inl rfl))
  have hrA : S.root ∈ A := hmem.mpr (Or.inr (Or.inr rfl))
  have hpA : S.parent v ∈ A := hmem.mpr (Or.inl (S.scale_lt v hv))
  have hleaf (w : Fin V) (hw : w ∈ A.erase v) : S.parent w ≠ v := by
    have ⟨hwv, hwA⟩ := Finset.mem_erase.mp hw
    intro hp
    rcases hmem.mp hwA with hlt | h | h
    · have hwr : w ≠ S.root := by
        intro hwr
        exact hv (hp.symm.trans (hwr ▸ S.parent_root))
      have h := S.scale_lt w hwr
      rw [hp] at h
      exact (lt_asymm hlt h)
    · exact hwv h
    · exact hv (hp.symm.trans (h ▸ S.parent_root))
  have hA (w : Fin V) (hw : w ∈ A) : S.parent w ∈ A := by
    by_cases hwr : w = S.root
    · rw [hwr, S.parent_root]
      exact hrA
    rcases hmem.mp hw with h | rfl | h
    · exact hmem.mpr (Or.inl (h.trans (S.scale_lt w hwr)))
    · exact hpA
    · exact (hwr h).elim
  have hrE : S.root ∈ A.erase v := Finset.mem_erase.mpr ⟨hv.symm, hrA⟩
  have hpE : S.parent v ∈ A.erase v :=
    Finset.mem_erase.mpr ⟨fun h ↦ (S.scale_lt v hv).ne (congrArg S.scale h).symm, hpA⟩
  let g (q : Cells d V) : ℝ≥0∞ := if q S.root = q₀ ∧ q v = c then 1 else 0
  let k (q : Cells d V) : ℝ≥0∞ :=
    if q S.root = q₀ then S.kernel (Function.update q v c) v else 0
  have hg (w : Fin V) (hw : w ∉ A) (q : Cells d V) (z : Fin d → ℤ) :
      g (Function.update q w z) = g q := by
    have hr : S.root ≠ w := fun h ↦ hw (h ▸ hrA)
    have hvw : v ≠ w := fun h ↦ hw (h ▸ hvA)
    simp only [g, Function.update_of_ne hr, Function.update_of_ne hvw]
  have hk (w : Fin V) (hw : w ∉ A.erase v) (q : Cells d V) (z : Fin d → ℤ) :
      k (Function.update q w z) = k q := by
    have hr : S.root ≠ w := fun h ↦ hw (h ▸ hrE)
    have hp : S.parent v ≠ w := fun h ↦ hw (h ▸ hpE)
    have hpv := (Finset.mem_erase.mp hpE).1
    have he := S.samplingKernel_congr v
      (by simp only [Function.update_self] :
        Function.update (Function.update q w z) v c v = Function.update q v c v)
      (by simp only [Function.update_of_ne hpv, Function.update_of_ne hp] :
        Function.update (Function.update q w z) v c (S.parent v) =
          Function.update q v c (S.parent v))
    simp only [k, Function.update_of_ne hr, he]
  have hinner (q : Cells d V) :
      (∑' z, g (Function.update q v z) * S.kernel (Function.update q v z) v) = k q := by
    rw [tsum_eq_single c]
    · by_cases hr : q S.root = q₀
      · simp only [g, k, Function.update_of_ne hv.symm, Function.update_self, hr, and_self,
          ite_true, one_mul]
      · simp only [g, k, Function.update_of_ne hv.symm, hr, false_and, ite_false, zero_mul]
    · intro z hz
      simp only [g, Function.update_self, hz, and_false, ite_false, zero_mul]
  have h := (mass_restrict S Finset.univ A (Finset.subset_univ _)
      (fun _ _ ↦ Finset.mem_univ _) hA g hg).trans (mass_erase S A v hvA hleaf g)
  simp only [hinner] at h
  have hc := h.trans (mass_restrict S Finset.univ (A.erase v) (Finset.subset_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun w hw ↦ Finset.mem_erase.mpr
      ⟨hleaf w hw, hA w (Finset.mem_erase.mp hw).2⟩) k hk).symm
  have hπ' : ∀ q, π q = ∏ w, S.kernel q w := hπ
  simp only [hπ']
  simpa only [mass_univ, g, k, ite_mul, one_mul, zero_mul] using hc

end IntermittentField.SamplingTree
