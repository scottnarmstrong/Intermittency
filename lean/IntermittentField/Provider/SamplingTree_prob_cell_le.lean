module

public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.SamplingTree_prescribedCount
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Sampling.Law.Product
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Intervals

/-! Proof of `IntermittentField.SamplingTree.prob_cell_le`. -/


public section

open AnomalousScaling ProbabilityTheory
open scoped ENNReal

namespace IntermittentField.Provider.SamplingTree

variable {d V : ℕ}

private theorem parentDepth_succ (S : IntermittentField.SamplingTree d V) {v : Fin V}
    (hv : v ≠ S.root) :
    Nat.find (S.reach_root v) = Nat.find (S.reach_root (S.parent v)) + 1 := by
  classical
  have he (k : ℕ) : S.parent^[k + 1] v = S.parent^[k] (S.parent v) :=
    Function.iterate_succ_apply S.parent k v
  have hex : ∃ k, S.parent^[k + 1] v = S.root :=
    (S.reach_root (S.parent v)).imp fun k hk ↦ (he k).trans hk
  rw [Nat.find_comp_succ (S.reach_root v) hex hv]
  congr 1

private theorem prescribedCount_parent (S : IntermittentField.SamplingTree d V) {v : Fin V}
    (hv : v ≠ S.root) :
    S.prescribedCount v = S.prescribedCount (S.parent v) + if (S.addr v).isSome then 1 else 0 := by
  classical
  unfold IntermittentField.SamplingTree.prescribedCount
  rw [parentDepth_succ S hv]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_range_succ',
    Function.iterate_succ_apply, Function.iterate_zero_apply]
  rfl

private theorem scale_le_root (S : IntermittentField.SamplingTree d V) (v : Fin V) :
    S.scale v ≤ S.scale S.root := by
  have hstep (w : Fin V) : S.scale w ≤ S.scale (S.parent w) := by
    by_cases hw : w = S.root
    · simp only [hw, S.parent_root, le_refl]
    · exact (S.scale_lt w hw).le
  obtain ⟨k, hk⟩ := S.reach_root v
  have hiter (j : ℕ) : S.scale v ≤ S.scale (S.parent^[j] v) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  exact hk ▸ hiter k

private theorem kernel_parent_cell (S : IntermittentField.SamplingTree d V) {v : Fin V}
    (hv : v ≠ S.root) (q : Fin V → Fin d → ℤ) (c : Fin d → ℤ)
    (h : S.kernel (Function.update q v c) v ≠ 0) :
    q (S.parent v) = cellOf (S.scale (S.parent v)) (latticePt (S.scale v) c) := by
  classical
  let n := S.scale v
  let k := S.scale (S.parent v)
  let x := q (S.parent v)
  have hnk : n ≤ k := (S.scale_lt v hv).le
  have hp : S.parent v ≠ v := fun he ↦ (S.scale_lt v hv).ne (congrArg S.scale he).symm
  have hrel : c - (3 : ℤ) ^ (k - n).toNat • x ∈ cellIndex d n k := by
    simp only [IntermittentField.SamplingTree.kernel, ite_eq_right hv, Function.update_self,
      Function.update_of_ne hp] at h
    change (match S.addr v with
      | none => if c - (3 : ℤ) ^ (k - n).toNat • x ∈ cellIndex d n k then
          (3 : ℝ≥0∞)⁻¹ ^ (d * (k - n).toNat) else 0
      | some a => if c = (3 : ℤ) ^ (k - n).toNat • x + a then 1 else 0) ≠ 0 at h
    cases ha : S.addr v with
    | none =>
      simp only [ha] at h
      split at h
      · assumption
      · exact (h rfl).elim
    | some a =>
      simp only [ha] at h
      split at h
      · rename_i he
        rw [he, add_sub_cancel_left]
        exact S.addr_mem v a ha
      · exact (h rfl).elim
  have hlattice : latticePt n c =
      latticePt k x + latticePt n (c - (3 : ℤ) ^ (k - n).toNat • x) := by
    ext i
    have hpow : (3 : ℝ) ^ n * (3 : ℝ) ^ (k - n).toNat = (3 : ℝ) ^ k := by
      rw [← zpow_natCast (3 : ℝ), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        Int.toNat_of_nonneg (sub_nonneg.mpr hnk)]
      congr 1
      omega
    simp only [latticePt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_sub, ← mul_assoc, hpow]
    ring
  have hm : latticePt n c ∈ cube (latticePt k x) k := by
    rw [hlattice]
    exact TwoLevel.two_window_grid_centre_mem_iff.mpr hrel
  exact (cellOf_eq_of_mem hm).symm

private theorem joint_le_parent (S : IntermittentField.SamplingTree d V)
    (π : PMF (Fin V → Fin d → ℤ)) (hπ : S.IsSamplingLaw π)
    {v : Fin V} (hv : v ≠ S.root) (q₀ c : Fin d → ℤ) :
    (∑' q, if q S.root = q₀ ∧ q v = c then π q else 0) ≤
      (if (S.addr v).isSome then 1 else
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent v) - S.scale v).toNat)) *
      ∑' q, if q S.root = q₀ ∧
        q (S.parent v) = cellOf (S.scale (S.parent v)) (latticePt (S.scale v) c) then π q else 0 := by
  classical
  rw [S.samplingKernel_joint_tsum π hπ v hv, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q ↦ ?_
  by_cases h : q S.root = q₀
  · rw [ite_eq_left h]
    by_cases hzero : S.kernel (Function.update q v c) v = 0
    · simp only [hzero, zero_mul, zero_le]
    · have hp := kernel_parent_cell S hv q c hzero
      rw [ite_eq_left (And.intro h hp)]
      apply mul_le_mul_left
      unfold IntermittentField.SamplingTree.kernel
      rw [ite_eq_right hv]
      cases S.addr v <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_false, ite_true] <;> split <;> first | exact le_rfl | exact zero_le
  · rw [ite_eq_right h]
    exact zero_le

private theorem kernel_bound_prescribed_step (S : IntermittentField.SamplingTree d V) (v : Fin V) :
    (if (S.addr v).isSome then 1 else
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent v) - S.scale v).toNat)) ≤
      (3 : ℝ≥0∞) ^ (d * (if (S.addr v).isSome then 1 else 0) * S.buffer) *
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent v) - S.scale v).toNat) := by
  classical
  cases ha : S.addr v with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false,
      mul_zero, zero_mul, pow_zero, one_mul, le_refl]
  | some a =>
    have hv : v ∈ Finset.univ.filter (fun w ↦ (S.addr w).isSome) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [ha, Option.isSome_some]⟩
    have hbuf : (S.scale (S.parent v) - S.scale v).toNat ≤ S.buffer := Finset.le_sup
      (f := fun w ↦ (S.scale (S.parent w) - S.scale w).toNat) hv
    let gap := d * (S.scale (S.parent v) - S.scale v).toNat
    simp only [Option.isSome_some, ite_true, mul_one]
    change 1 ≤ (3 : ℝ≥0∞) ^ (d * S.buffer) * (3 : ℝ≥0∞)⁻¹ ^ gap
    calc
      1 = (3 : ℝ≥0∞) ^ gap * (3 : ℝ≥0∞)⁻¹ ^ gap := by
        rw [← ENNReal.inv_pow]
        exact (ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
          (ENNReal.pow_ne_top (by norm_num))).symm
      _ ≤ _ := mul_le_mul_left
        (pow_le_pow_right' (by norm_num) (Nat.mul_le_mul_left d hbuf)) _

/-- The claim in Definition 3.5 (`01-statements.tex:281`, last sentence), as a lemma: given the cell of the root, the
law of `Q_v` gives to each cell a probability at most `3^{d a K₁}` times the uniform one, `3^{−d(s(root) − s(v))}`. -/
theorem prob_cell_le (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ))
    (hπ : S.IsSamplingLaw π) (v : Fin V) (q₀ c : Fin d → ℤ) :
    π.toOuterMeasure {q | q S.root = q₀ ∧ q v = c} ≤
      (3 : ℝ≥0∞) ^ (d * S.prescribedCount v * S.buffer) *
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale S.root - S.scale v).toNat) *
          π.toOuterMeasure {q | q S.root = q₀} := by
  classical
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  induction v using (measure (fun w : Fin V ↦ Nat.find (S.reach_root w))).wf.induction
    generalizing c with
  | h v ih =>
    by_cases hv : v = S.root
    · subst v
      have hdepth : Nat.find (S.reach_root S.root) = 0 :=
        Nat.find_eq_zero (S.reach_root S.root) |>.mpr rfl
      simp only [IntermittentField.SamplingTree.prescribedCount, hdepth, Finset.range_zero,
        Finset.filter_empty, Finset.card_empty, mul_zero, zero_mul, sub_self, Int.toNat_zero,
        pow_zero, one_mul]
      refine ENNReal.tsum_le_tsum fun q ↦ ?_
      split
      · rename_i h
        rw [ite_eq_left h.1]
      · exact zero_le
    · have hdepth : Nat.find (S.reach_root (S.parent v)) < Nat.find (S.reach_root v) := by
        rw [parentDepth_succ S hv]
        exact Nat.lt_succ_self _
      have hparent := ih (S.parent v) hdepth
        (cellOf (S.scale (S.parent v)) (latticePt (S.scale v) c))
      have hscale : d * (S.scale S.root - S.scale v).toNat =
          d * (S.scale S.root - S.scale (S.parent v)).toNat +
            d * (S.scale (S.parent v) - S.scale v).toNat := by
        have h₁ := scale_le_root S (S.parent v)
        have h₂ := S.scale_lt v hv
        rw [← Nat.mul_add]
        congr 1
        omega
      refine (joint_le_parent S π hπ hv q₀ c).trans
        ((mul_le_mul' (kernel_bound_prescribed_step S v) hparent).trans_eq ?_)
      simp only [prescribedCount_parent S hv, hscale, Nat.mul_add, Nat.add_mul, pow_add]
      ac_rfl

end IntermittentField.Provider.SamplingTree
