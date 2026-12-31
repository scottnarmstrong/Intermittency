module

public import IntermittentField.Frozen.Defs.SamplingTree_kernel
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The single-vertex kernels in Definition 3.5 have total mass one. -/

public section

open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.SamplingTree

variable {d V : ℕ}

private theorem tsum_uniform_cellIndex {n k : ℤ} (h : n ≤ k) :
    (∑' z : Fin d → ℤ, (cellIndex d n k).indicator
      (fun _ ↦ ((Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹)) z) = 1 := by
  classical
  have hf := finite_cellIndex_of_le (d := d) h
  let : Fintype (cellIndex d n k) := hf.fintype
  have hcard : Nat.card (cellIndex d n k) ≠ 0 := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow h]
    positivity
  rw [← tsum_subtype, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)

/-- Only the sampled vertex and, away from the root, its parent enter its kernel. -/
theorem samplingKernel_congr (S : SamplingTree d V) {q q' : Fin V → Fin d → ℤ}
    (w : Fin V) (hw : q w = q' w) (hp : q (S.parent w) = q' (S.parent w)) :
    S.kernel q w = S.kernel q' w := by
  unfold kernel
  split
  · rw [hw]
  · cases S.addr w <;> rw [hw, hp]

/-- Summing a vertex's kernel over its own cell, with every other coordinate fixed, gives one. -/
theorem samplingKernel_tsum_update (S : SamplingTree d V) (q : Fin V → Fin d → ℤ)
    (w : Fin V) : (∑' z, S.kernel (Function.update q w z) w) = 1 := by
  classical
  by_cases hw : w = S.root
  · simp only [kernel, ite_eq_left hw, Function.update_self]
    simpa only [Set.indicator_apply] using tsum_uniform_cellIndex (d := d) (S.scale_le w)
  have hp : S.parent w ≠ w := fun h ↦ (S.scale_lt w hw).ne (congrArg S.scale h).symm
  let shift := (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w)
  simp only [kernel, ite_eq_right hw, Function.update_self, Function.update_of_ne hp]
  change (∑' z, match S.addr w with
    | none => if z - shift ∈ cellIndex d (S.scale w) (S.scale (S.parent w)) then
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent w) - S.scale w).toNat) else 0
    | some a => if z = shift + a then 1 else 0) = 1
  cases haddr : S.addr w with
  | none =>
    have h := tsum_uniform_cellIndex (d := d) (S.scale_lt w hw).le
    rw [← Equiv.tsum_eq (Equiv.addRight shift)]
    change (∑' z, (if z + shift - shift ∈ cellIndex d (S.scale w) (S.scale (S.parent w)) then
      (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent w) - S.scale w).toNat) else 0)) = 1
    simp only [add_sub_cancel_right]
    simpa only [Set.indicator_apply, Nat.card_coe_set_eq,
      TwoLevel.ncard_cellIndex_eq_pow (S.scale_lt w hw).le, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow] using h
  | some a =>
    rw [tsum_eq_single (shift + a)]
    · simp
    · intro z hz
      simp only [ite_eq_right hz]

end IntermittentField.SamplingTree
