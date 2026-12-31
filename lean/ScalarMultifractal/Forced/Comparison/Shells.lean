module

public import AnomalousScaling.Frozen.Defs.coeffField
import AnomalousScaling.TwoLevel.Defs.ShellBand
import SpontaneousStochasticity.Gaussian.Field.ShellField

/-! # Environments with prescribed cutoffs (Section 13)

Source: `sections/14-forced.tex:19-32`. The estimates of AZ on a cell are for the cutoffs `a_r` of
an environment. The field with all shells is, on the cubes of a cell, such a cutoff: the shells
above a scale `p` can be replaced by shells for which the cutoffs `k_r`, `r > p`, are `k_p + A_r`,
for any `C²` antisymmetric fields `A_r`. For the field `b_V` of the source, `A_r` is the sum of all
the shells above `p` up to a constant which depends on `r`. -/

public section

open Homogenization AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The descending series of an environment does not see its shells above `p`. -/
private theorem lowerTailGood_of_eq_below {ω ω' : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    {p : ℤ}
    (h : ∀ k ≤ p, ω' k = ω k) : Cutoff.LowerTailGood ω' := by
  intro ell m
  have hs : Summable fun r : ℕ ↦ Cutoff.localCubeControl ell (ω' (m - r)) := by
    rw [← summable_nat_add_iff (m - p).toNat]
    refine ((summable_nat_add_iff (m - p).toNat).2 (Cutoff.lowerTailGood_summable hω ell m)).congr
      fun r ↦ ?_
    rw [h _ (by push_cast; lia)]
  obtain ⟨C, hC⟩ := exists_nat_ge (∑' r : ℕ, Cutoff.localCubeControl ell (ω' (m - r)))
  exact ⟨C, fun q ↦ (hs.sum_le_tsum _ fun r _ ↦ Cutoff.localCubeControl_nonneg ell _).trans hC⟩

/-- **Prescribed cutoffs.** If `A_r` are `C²` antisymmetric fields with `A_p = 0`, there is an
environment whose cutoff field `a_r` is `a_p + A_r` for every `r ≥ p`, where `a_p` is the cutoff
field of `ω`. -/
theorem exists_prescribed_cutoffs {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (p : ℤ)
    (A : ℤ → Vec d → Mat d) (hA : ∀ r, ContDiff ℝ 2 (A r))
    (hskew : ∀ r y i j, A r y i j = -A r y j i)
    (h0 : ∀ y, A p y = 0) :
    ∃ ω' : ℤ → ShellField d, ∀ (ν : ℝ) (r : ℤ), p ≤ r → ∀ y, coeffField ν r ω' y =
      coeffField ν p ω y + A r y := by
  classical
  let J (k : ℤ) : ShellField d := SpontaneousStochasticity.Gaussian.shellFieldOfContDiff
    (fun y ↦ A k y - A (k - 1) y) ((hA k).sub (hA (k - 1))) fun y i j ↦ by
      rw [Matrix.sub_apply, Matrix.sub_apply, hskew k y i j, hskew (k - 1) y i j]
      ring
  have hJ (k : ℤ) (y : Vec d) : J k y = A k y - A (k - 1) y :=
    SpontaneousStochasticity.Gaussian.shellFieldOfContDiff_apply _ _ y
  let ω' : ℤ → ShellField d := fun k ↦ if k ≤ p then ω k else J k
  have hlow (k : ℤ) (hk : k ≤ p) : ω' k = ω k := ite_eq_left hk
  have hω' := lowerTailGood_of_eq_below hω hlow
  refine ⟨ω', fun ν r hr y ↦ ?_⟩
  have hp : coeffField ν p ω' y = coeffField ν p ω y := by
    simp only [coeffField, dite_eq_left hω, dite_eq_left hω', Cutoff.coefficientCutoff_apply]
    refine congrArg _ ?_
    ext i j
    rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
    refine tsum_congr fun s ↦ ?_
    change ω' (p - s) y i j = ω (p - s) y i j
    rw [hlow _ (by lia)]
  rw [coeffField_eq_add_shellBand ν ω' p r, hp]
  refine congrArg _ ?_
  have hsum : shellBand ω' p r y = ∑ k ∈ Finset.Ioc p r, ω' k y := by
    simp only [shellBand, cutoffSum, dite_eq_left hω']
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω', hω'⟩ hr,
      Cutoff.finiteShellIncrement_apply]
    rfl
  rw [hsum]
  clear hsum
  induction r, hr using Int.leInduction with
  | base => rw [Finset.Ioc_self, Finset.sum_empty, h0]
  | succ r hr ih =>
    have hset : Finset.Ioc p (r + 1) = insert (r + 1) (Finset.Ioc p r) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      lia
    have hi : ω' (r + 1) y = A (r + 1) y - A r y := by
      have : ω' (r + 1) = J (r + 1) := ite_eq_right (by lia)
      rw [this, hJ, add_sub_cancel_right]
    rw [hset, Finset.sum_insert (by simp), hi]
    rw [ih, sub_add_cancel]

end ScalarMultifractal.Forced
