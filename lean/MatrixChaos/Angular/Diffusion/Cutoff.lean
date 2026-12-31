module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Cutoffs on annuli

A function of class `C²` off the origin agrees, on an open annulus `{a/2 < |y|² < 2b}`, with a
`C²` function of compact support in `ℝ^d`.
-/

public section

open Filter Topology Set Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- A `C²` function of compact support equal to `g` near every point of the annulus
`a / 2 < |y|² < 2 b`. -/
theorem exists_contDiff_cutoff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiffOn ℝ 2 g {y | y ≠ 0}) :
    ∃ h : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 h ∧ HasCompactSupport h ∧
      ∀ y, a / 2 < y ⬝ᵥ y → y ⬝ᵥ y < 2 * b → h =ᶠ[𝓝 y] g := by
  have hr : ContDiff ℝ 2 fun y : Fin d → ℝ => y ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  have hrc : Continuous fun y : Fin d → ℝ => y ⬝ᵥ y := hr.continuous
  let χ : (Fin d → ℝ) → ℝ := fun y =>
    Real.smoothTransition (4 * (y ⬝ᵥ y) / a - 1) * Real.smoothTransition (2 - (y ⬝ᵥ y) / (2 * b))
  have hχ : ContDiff ℝ 2 χ := by
    refine ContDiff.mul (Real.smoothTransition.contDiff.comp ?_) (Real.smoothTransition.contDiff.comp ?_)
    · exact ((contDiff_const.mul hr).div_const a).sub contDiff_const
    · exact contDiff_const.sub (hr.div_const _)
  have hχ0 : ∀ y, y ⬝ᵥ y ≤ a / 4 → χ y = 0 := fun y hy => by
    simp only [χ, Real.smoothTransition.zero_of_nonpos (show 4 * (y ⬝ᵥ y) / a - 1 ≤ 0 by
      rw [sub_nonpos, div_le_one ha]; linarith), zero_mul]
  have hχ1 : ∀ y, a / 2 ≤ y ⬝ᵥ y → y ⬝ᵥ y ≤ 2 * b → χ y = 1 := fun y h1 h2 => by
    simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (y ⬝ᵥ y) / a - 1 by
      rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - (y ⬝ᵥ y) / (2 * b) by
        rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith), mul_one]
  have hχ4 : ∀ y, 4 * b ≤ y ⬝ᵥ y → χ y = 0 := fun y hy => by
    simp only [χ, Real.smoothTransition.zero_of_nonpos (show 2 - (y ⬝ᵥ y) / (2 * b) ≤ 0 by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith), mul_zero]
  refine ⟨fun y => χ y * g y, ?_, ?_, fun y h1 h2 => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      have hnhds : {z : Fin d → ℝ | z ⬝ᵥ z < a / 4} ∈ 𝓝 (0 : Fin d → ℝ) :=
        (isOpen_lt hrc continuous_const).mem_nhds (by simpa using (by positivity : 0 < a / 4))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with z hz
      simp [hχ0 z hz.le]
    · exact hχ.contDiffAt.mul (hg.contDiffAt (isOpen_ne.mem_nhds hy))
  · refine HasCompactSupport.of_support_subset_isCompact (K := {y | y ⬝ᵥ y ≤ 4 * b}) ?_ ?_
    · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hrc continuous_const) ?_
      refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 4 * b + 1)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : y i * y i ≤ y ⬝ᵥ y := Finset.single_le_sum (f := fun j => y j * y j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h2 : y ⬝ᵥ y ≤ 4 * b := hy
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|y i| - 1), sq_abs (y i), abs_nonneg (y i)]
    · intro y hy
      by_contra hcon
      simp only [mem_ofPred_eq, not_le] at hcon
      exact hy (by simp [hχ4 y hcon.le])
  · have hopen : IsOpen {z : Fin d → ℝ | a / 2 < z ⬝ᵥ z ∧ z ⬝ᵥ z < 2 * b} :=
      (isOpen_lt continuous_const hrc).inter (isOpen_lt hrc continuous_const)
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with z hz
    simp [hχ1 z hz.1.le hz.2.le]

end MatrixChaos
