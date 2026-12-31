module

public import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Weighted.TransferB.Dilution
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Canonical errors from top cubes

The top-cube comparison in AZ, sections/07-root.tex:447–450.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem canonicalPlus_elliptic [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (V : Window d) (L : ℤ) (ω : ℤ → ShellField d) :
    IsUniformlyElliptic (V.nbhd (rhoC d + 3)) (canonicalField ν V L .plus ω) := by
  let H := volumeAverageMat V.bigCube (fun z ↦ coeffField ν L ω z - coeffField ν V.scale ω z)
  have hH : matTranspose H = -H := by
    refine AnomalousScaling.Weighted.matTranspose_volumeAverageMat_of_skew
      (rotCube_isDomain V.rot.2 V.centre _).1.measurableSet (fun z _ ↦ ?_)
    ext j k
    have hL := coeffField_add_swap ν L ω z j k
    have hl := coeffField_add_swap ν V.scale ω z j k
    change coeffField ν L ω z k j - coeffField ν V.scale ω z k j =
      -(coeffField ν L ω z j k - coeffField ν V.scale ω z j k)
    linarith only [hL, hl]
  have hneg : matTranspose (-H) = -(-H) := by
    change Matrix.transpose (-H) = -(-H)
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hH
  have hUb := rootNear_isBounded_nbhd V (rhoC d + 3)
  have : IsFiniteMeasure (volume.restrict (V.nbhd (rhoC d + 3))) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  change IsUniformlyElliptic _ (fun x ↦ coeffField ν L ω x - H)
  simp_rw [sub_eq_add_neg (coeffField ν L ω _) H]
  exact (coeffField_isUniformlyElliptic hν L ω hUb).add_constant_skew hneg

/-- At zero radius the canonical plus error is bounded by the sum of the
ordinary errors on its top cubes, with the normalization 3^(2s). -/
theorem canonicalPlus_le_sum_top [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (γ : ℝ) (σ : ℤ → ℝ) (V : Window d) (L : ℤ) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 32) (hσ : 0 < σ V.scale)
    (ω : ℤ → ShellField d) (S : Finset (Vec d))
    (hS : ∀ x ∈ S, x ∈ V.family .plus (V.scale + 2))
    (hcover : ∀ k, ∀ x ∈ V.family .plus k, ∃ y ∈ S, ∃ z ∈ cellIndex d k (V.scale + 2),
      x = y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) :
    canonicalError ν γ σ V L .plus s 0 ω ≤ ENNReal.ofReal
      ((3 : ℝ) ^ (2 * s) * ∑ x ∈ S, homogErrorS s (V.rot : Mat d) x (V.scale + 2)
        (canonicalField ν V L .plus ω) (σ V.scale)) := by
  let i := V.scale + 2
  let a := canonicalField ν V L .plus ω
  let R : Mat d := V.rot
  let c := σ V.scale
  have ha := canonicalPlus_elliptic hν V L ω
  have hsub j x (hx : x ∈ V.family .plus j) :
      rotCube R x j ⊆ V.nbhd (rhoC d + 3) :=
    subset_closure.trans (V.closure_rotCube_family_subset hx)
  rw [canonicalError_zero_radius hν γ V hσ L .plus hs hs' ω]
  rw [(V.ofReal_error .plus hs hs' ha (fun j Q ⟨x, hx, hQ⟩ ↦
    hQ ▸ hsub j x hx) hσ).2]
  let w (n : ℕ) := (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ))
  have hbase : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * s)) := sub_nonneg.2
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs]))
  have hw n : 0 ≤ w n := mul_nonneg hbase (Real.rpow_nonneg (by norm_num) _)
  let J x (n : ℕ) := sSup ((fun Q ↦ coarseJ Q a c) '' triadicSubcubes R x i (i - n))
  have hJ x n : 0 ≤ J x n := Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..)
  let E x := homogErrorS s R x i a c
  have hE x : 0 ≤ E x := homogErrorS_nonneg hs ..
  have hseries x (hx : x ∈ S) : HasSum (fun n ↦ w n * J x n) (E x ^ 2) :=
    hasSum_homogErrorS_sq V.rot.2 (perturb_elliptic_restrict ha (hsub i x (hS x hx))) hs hσ
  have hcomp (n : ℕ) :
      (⨆ x ∈ V.family .plus (i - n), ENNReal.ofReal (coarseJ (rotCube R x (i - n)) a c)) ≤
        ∑ y ∈ S, ENNReal.ofReal (J y n) := by
    refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := hcover _ x hx
    have hmem : rotCube R (y + (3 : ℝ) ^ (i - (n : ℤ)) • fun j ↦ (z j : ℝ))
        (i - n) ∈ triadicSubcubes R y i (i - n) := ⟨z, hz, rfl⟩
    exact (ENNReal.ofReal_le_ofReal (le_csSup
      ((AnomalousScaling.Weighted.finite_triadicSubcubes R y (by omega : i - (n : ℤ) ≤ i)).image _).bddAbove
      (Set.mem_image_of_mem (fun Q ↦ coarseJ Q a c) hmem))).trans
      (Finset.single_le_sum (f := fun x ↦ ENNReal.ofReal (J x n)) (fun _ _ ↦ zero_le) hy)
  have hwgt (n : ℕ) : (3 : ℝ) ^ (-(2 * s) * ((V.scale - (i - n) : ℤ) : ℝ)) =
      (3 : ℝ) ^ (4 * s) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    simp only [i, Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
    ring
  change (_ * (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * ((V.scale - (i - n) : ℤ) : ℝ))) *
    ⨆ x ∈ V.family .plus (i - n), ENNReal.ofReal (coarseJ (rotCube R x (i - n)) a c))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (2 * s) * ∑ x ∈ S, E x)
  have hbound :
      ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s))) *
        (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * ((V.scale - (i - n) : ℤ) : ℝ))) *
          ⨆ x ∈ V.family .plus (i - n), ENNReal.ofReal (coarseJ (rotCube R x (i - n)) a c)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (4 * s)) * ∑ x ∈ S, ENNReal.ofReal (E x ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (4 * s)) *
          ∑ y ∈ S, ENNReal.ofReal (w n * J y n) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        rw [hwgt n, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        have hprod :
            ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s))) *
              (ENNReal.ofReal ((3 : ℝ) ^ (4 * s)) *
                ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * (n : ℝ)))) =
              ENNReal.ofReal ((3 : ℝ) ^ (4 * s)) * ENNReal.ofReal (w n) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul hbase]
        rw [← mul_assoc, hprod, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        refine (mul_le_mul' le_rfl (hcomp n)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ (ENNReal.ofReal_mul (hw n)).symm
      _ = _ := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n) (hJ y n))
          (hseries y hy).summable, (hseries y hy).tsum_eq]
  refine (ENNReal.rpow_le_rpow hbound (by norm_num)).trans ?_
  have hsq : ∑ x ∈ S, E x ^ 2 ≤ (∑ x ∈ S, E x) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun x _ ↦ hE x
  have hsum : 0 ≤ ∑ x ∈ S, E x := Finset.sum_nonneg fun x _ ↦ hE x
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (by positivity)))
    (by norm_num)).trans_eq ?_
  rw [show (3 : ℝ) ^ (4 * s) = ((3 : ℝ) ^ (2 * s)) ^ 2 by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring, ← mul_pow, ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

end AnomalousScaling.Root
