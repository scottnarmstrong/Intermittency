module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # A smooth bump with constant periodization on the cell grid

The coordinate bump is a difference of two translates of a smooth step.
Its periodization telescopes to two in each coordinate.
-/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization Set

private noncomputable def smoothStep (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x + 1 / 2)

private theorem smoothStep_zero {x : ℝ} (hx : x ≤ -(1 / 8 : ℝ)) : smoothStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

private theorem smoothStep_one {x : ℝ} (hx : (1 / 8 : ℝ) ≤ x) : smoothStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

private noncomputable def coordinateBump (x : ℝ) : ℝ :=
  smoothStep (x + 1) - smoothStep (x - 1)

private theorem coordinateBump_nonneg (x : ℝ) : 0 ≤ coordinateBump x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

private theorem coordinateBump_le_one (x : ℝ) : coordinateBump x ≤ 1 :=
  (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

private theorem coordinateBump_one {x : ℝ} (hx : |x| ≤ 1 / 2) : coordinateBump x = 1 := by
  obtain ⟨hl, hh⟩ := abs_le.mp hx
  unfold coordinateBump
  rw [smoothStep_one (by linarith only [hl]), smoothStep_zero (by linarith only [hh]), sub_zero]

private theorem coordinateBump_zero {x : ℝ} (hx : (9 / 8 : ℝ) ≤ |x|) : coordinateBump x = 0 := by
  rcases le_abs.mp hx with hx | hx
  · unfold coordinateBump
    rw [smoothStep_one (by linarith only [hx]), smoothStep_one (by linarith only [hx]), sub_self]
  · unfold coordinateBump
    rw [smoothStep_zero (by linarith only [hx]), smoothStep_zero (by linarith only [hx]), sub_self]

private theorem coordinateBump_smooth : ContDiff ℝ (⊤ : ℕ∞) coordinateBump := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) smoothStep := by
    unfold smoothStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact (hg.comp (contDiff_id.add contDiff_const)).sub (hg.comp (contDiff_id.sub contDiff_const))

private theorem coordinateBump_sum (t : ℝ) :
    ∑ i ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 2), coordinateBump (t - (i : ℝ)) = 2 := by
  let k := ⌊t⌋
  have hk : (k : ℝ) ≤ t := Int.floor_le t
  have hk' : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  have hs : Finset.Icc (k - 1) (k + 2) = {k - 1, k, k + 1, k + 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  change ∑ i ∈ Finset.Icc (k - 1) (k + 2), coordinateBump (t - (i : ℝ)) = 2
  rw [hs]
  simp only [Finset.sum_insert (by simp; omega : k - 1 ∉ ({k, k + 1, k + 2} : Finset ℤ)),
    Finset.sum_insert (by simp : k ∉ ({k + 1, k + 2} : Finset ℤ)),
    Finset.sum_insert (by simp : k + 1 ∉ ({k + 2} : Finset ℤ)), Finset.sum_singleton,
    coordinateBump, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  rw [show t - ((k : ℝ) - 1) + 1 = t - k + 2 by ring,
    show t - ((k : ℝ) - 1) - 1 = t - k by ring,
    show t - ((k : ℝ) + 1) + 1 = t - k by ring,
    show t - ((k : ℝ) + 1) - 1 = t - k - 2 by ring,
    show t - ((k : ℝ) + 2) + 1 = t - k - 1 by ring,
    show t - ((k : ℝ) + 2) - 1 = t - k - 3 by ring]
  rw [smoothStep_one (show (1 / 8 : ℝ) ≤ t - k + 2 by linarith only [hk]),
    smoothStep_one (show (1 / 8 : ℝ) ≤ t - k + 1 by linarith only [hk]),
    smoothStep_zero (show t - k - 2 ≤ -(1 / 8 : ℝ) by linarith only [hk']),
    smoothStep_zero (show t - k - 3 ≤ -(1 / 8 : ℝ) by linarith only [hk'])]
  ring

private theorem coordinateBump_eq_zero_of_notMem (t : ℝ) (i : ℤ)
    (hi : i ∉ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 2)) : coordinateBump (t - (i : ℝ)) = 0 := by
  have hlo : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hhi : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  apply coordinateBump_zero
  apply le_abs.mpr
  by_cases h : i ≤ ⌊t⌋ - 2
  · left
    have hc : (i : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast h
    linarith only [hlo, hc]
  · right
    have h' : ⌊t⌋ + 3 ≤ i := by
      simp only [Finset.mem_Icc] at hi
      omega
    have hc : (⌊t⌋ : ℝ) + 3 ≤ i := by exact_mod_cast h'
    linarith only [hhi, hc]

private noncomputable def partitionBump {d : ℕ} (x : Vec d) : ℝ :=
  ∏ i : Fin d, coordinateBump (3 * x i)

/-- The scale-one bump in sections/06-rate.tex:348–351 can be chosen so
that its periodization at spacing (1/3) is the constant (2^d). -/
theorem bilinear_partition_bump (d : ℕ) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ openCube 0 1 ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x ∈ closure (openCube 0 (3⁻¹ : ℝ)), ψ x = 1) ∧
      ∀ x : Vec d, (∑' k : Fin d → ℤ, ψ (fun i => x i - (k i : ℝ) / 3)) = (2 : ℝ) ^ d := by
  classical
  have hsupp : tsupport (partitionBump (d := d)) ⊆ Metric.closedBall 0 (3 / 8) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    intro i
    change |x i - 0| ≤ 3 / 8
    rw [sub_zero]
    by_contra! hxi
    have hzero : coordinateBump (3 * x i) = 0 := by
      apply coordinateBump_zero
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith only [hxi]
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  have hcomp : HasCompactSupport (partitionBump (d := d)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hsub : tsupport (partitionBump (d := d)) ⊆ openCube 0 1 := by
    rw [Classical.openCube_eq_supBall _ (by norm_num : (0 : ℝ) < 1)]
    exact hsupp.trans (Metric.closedBall_subset_ball (by norm_num))
  refine ⟨partitionBump, ?_, hcomp, hsub, ?_, ?_, ?_⟩
  · unfold partitionBump
    apply contDiff_prod
    intro i _
    exact coordinateBump_smooth.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  · intro x
    exact ⟨Finset.prod_nonneg fun i _ => coordinateBump_nonneg (3 * x i),
      Finset.prod_le_one₀ (fun i _ => coordinateBump_nonneg (3 * x i))
        (fun i _ => coordinateBump_le_one (3 * x i))⟩
  · intro x hx
    rw [Classical.closure_openCube_eq_supClosedBall _ (by norm_num : (0 : ℝ) < 3⁻¹),
      Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 3⁻¹ / 2)] at hx
    unfold partitionBump
    apply Finset.prod_eq_one
    intro i _
    apply coordinateBump_one
    have hxi : |x i - 0| ≤ (3⁻¹ : ℝ) / 2 := hx i
    rw [sub_zero] at hxi
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [hxi]
  · intro x
    let F (i : Fin d) := Finset.Icc (⌊3 * x i⌋ - 1) (⌊3 * x i⌋ + 2)
    have hf (k : Fin d → ℤ) :
        partitionBump (fun i => x i - (k i : ℝ) / 3) =
          ∏ i : Fin d, coordinateBump (3 * x i - (k i : ℝ)) := by
      unfold partitionBump
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    simp_rw [hf]
    rw [tsum_eq_sum (s := Fintype.piFinset F),
      ← Finset.prod_univ_sum F (fun i k => coordinateBump (3 * x i - (k : ℝ)))]
    · simp [F, coordinateBump_sum]
    · intro k hk
      rw [Fintype.mem_piFinset, not_forall] at hk
      obtain ⟨i, hi⟩ := hk
      exact Finset.prod_eq_zero (Finset.mem_univ i) (coordinateBump_eq_zero_of_notMem _ _ hi)

end SpontaneousStochasticity.Bilinear
