module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.zeroShell
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Fresh.Shell.Displays

/-!
# The fresh matrix with one shell replaced by zero

AZ Definition 3.10(b) and the proof of Proposition 3.13(b) (`sections/10-block.tex:28-32`):
replacing `j_k` by `0` removes from the fresh matrix its term `Γ_k`, which is linear in the
shell of scale `k`. The identity holds off the exceptional set, which is unchanged by the
replacement.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

variable {d : ℕ}

/-- Changing one shell keeps the lower tail summable. -/
theorem blk_lowerTailGood_update {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (k : ℤ)
    (j : ShellField d) : Cutoff.LowerTailGood (Function.update ω k j) := by
  intro ell m
  obtain ⟨C, hC⟩ := hω ell m
  let c := Cutoff.localCubeControl ell j
  have hc : 0 ≤ c := Cutoff.localCubeControl_nonneg ell j
  refine ⟨⌈(C : ℝ) + c⌉₊, fun q ↦ le_trans ?_ (Nat.le_ceil _)⟩
  have hterm : ∀ r ∈ Finset.range q,
      Cutoff.localCubeControl ell (Function.update ω k j (m - r)) ≤
        Cutoff.localCubeControl ell (ω (m - r)) + if r = (m - k).toNat then c else 0 := by
    intro r _
    by_cases h : m - (r : ℤ) = k
    · rw [h, Function.update_self, ite_eq_left (show r = (m - k).toNat by omega)]
      exact le_add_of_nonneg_left (Cutoff.localCubeControl_nonneg ell _)
    · rw [Function.update_of_ne h]
      refine le_add_of_nonneg_right ?_
      split_ifs
      exacts [hc, le_rfl]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  refine add_le_add (hC q) ?_
  split_ifs
  exacts [le_rfl, hc]

variable [NeZero d]

/-- The part `Γ_k` of the fresh matrix `T_{V,g}(D)` which is linear in the shell `k`. -/
@[expose] noncomputable def blkShellTerm (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
    (D : Set (Vec d)) (k : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  (sigmaBar M (l - g))⁻¹ •
    volumeAverageMat D (Fresh.oneShellMatrix (cube_isDomain x l) (ω k))

/-- Replacing `j_k` by `0` removes from the fresh matrix the term `Γ_k` of that shell. -/
theorem blk_freshMatrix_update (M : ABKModel d) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (k : ℤ) :
    freshMatrix M x l g D hD (Function.update ω k zeroShell) =
      freshMatrix M x l g D hD ω -
        if k ∈ Finset.Ioc (l - (g : ℤ)) l then blkShellTerm M x l g D k ω else 0 := by
  rw [Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M
      (blk_lowerTailGood_update hω k _),
    Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω]
  have hne (i : ℤ) (hi : i ≠ k) : Function.update ω k zeroShell i = ω i :=
    Function.update_of_ne hi ..
  split_ifs with hk
  · have h0 : volumeAverageMat D
        (Fresh.oneShellMatrix (cube_isDomain x l) (zeroShell (d := d))) = 0 := by
      have hz : ShellField.negate (zeroShell (d := d)) = zeroShell :=
        ShellField.ext fun y ↦ by
          rw [ShellField.negate_apply]
          exact neg_zero
      ext i m
      have h (y : Vec d) :
          Fresh.oneShellMatrix (cube_isDomain x l) (zeroShell (d := d)) y i m = 0 := by
        have h := Fresh.oneShellMatrix_negate (cube_isDomain x l) zeroShell y
        rw [hz] at h
        exact eq_zero_of_neg_eq (congrFun (congrFun h i) m).symm
      simp [volumeAverageMat, volumeAverage, h]
    rw [blkShellTerm, ← smul_sub, ← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add _ _ hk,
      Function.update_self, h0, add_zero, add_sub_cancel_right]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by rw [hne i (Finset.ne_of_mem_erase hi)])
  · rw [sub_zero]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
      rw [hne i fun h ↦ hk (h ▸ hi)])

end AnomalousScaling.Block
