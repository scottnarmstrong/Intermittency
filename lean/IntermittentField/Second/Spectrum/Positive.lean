module

public import IntermittentField.Second.Spectrum.Fourier

import IntermittentField.Second.Spectrum.Posdef

/-!
# `K̂` is a nonnegative form (`sections/10-second.tex:94-95`)

Easy direction of Bochner's theorem: `Σ ξ_{ab} ξ_{lc} K̂_{ab,lc}(p) ≥ 0` for every real matrix `ξ`
(in particular on antisymmetric matrices).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

theorem sospec_memLp_entry (z : Vec d) (a b : Fin d) : MemLp (fun j : ShellField d ↦ j z a b) 2 μ₀ := by
  obtain ⟨G, hG, hb⟩ := sospec_dominator M ‖z‖
  rw [hlaw] at hG hb
  refine hG.mono ((ShellField.measurable_eval_entry z a b).aestronglyMeasurable) ?_
  filter_upwards [hb] with j hj
  have h1 := (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans (hj z le_rfl).1
  rw [Real.norm_eq_abs]
  exact h1.trans (le_abs_self _) |>.trans_eq' rfl |>.trans (by simp)


/-- Easy direction of Bochner's theorem for `𝖪`: `K̂(p)` is a nonnegative quadratic form on matrices
(`sections/10-second.tex:94`; antisymmetric matrices are a special case). -/
theorem sospec_fourier_nonneg (hs : PointRangeDependence M)
    (ξ : Mat d) (p : Vec d) :
    0 ≤ ∑ a, ∑ b, ∑ l, ∑ c, ξ a b * ξ l c * sospecKhat μ₀ a b l c p := by
  have : IsProbabilityMeasure μ₀ := ⟨by
    rw [← hlaw, Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ]; simp⟩
  let X : Vec d → ShellField d → ℝ := fun z j ↦ ∑ a, ∑ b, ξ a b * j z a b
  let κ : Vec d → ℝ := fun u ↦ ∑ a, ∑ b, ∑ l, ∑ c, ξ a b * ξ l c * sospecK μ₀ a b l c u
  have hXm : ∀ z, Measurable (X z) := fun z ↦
    Finset.univ.measurable_sum fun a _ ↦ Finset.univ.measurable_sum fun b _ ↦
      (ShellField.measurable_eval_entry z a b).const_mul _
  have hXc : ∀ j : ShellField d, Continuous fun z ↦ X z j := fun j ↦
    continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_const.mul ((ShellField.contDiff_two j).continuous.matrix_elem a b)
  have hκc : Continuous κ :=
    continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun c _ ↦
        continuous_const.mul (sospec_K_continuous hlaw a b l c)
  have hκs : HasCompactSupport κ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt d)) fun z hz ↦ by
      have hz' : Real.sqrt d ≤ Book.Ch02.vecNorm z := by
        rw [mem_closedBall_zero_iff, not_le] at hz
        exact hz.le.trans (sospec_norm_le_vecNorm z)
      simp [κ, sospec_K_support hlaw hz' hs]
  have hL2 : ∀ z, MemLp (X z) 2 μ₀ := fun z ↦
    memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦
      (sospec_memLp_entry hlaw z a b).const_mul _
  have hcov : ∀ z w, ∫ j, X z j * X w j ∂μ₀ = κ (z - w) := by
    intro z w
    have : ∀ j, X z j * X w j = ∑ a, ∑ b, ∑ l, ∑ c, ξ a b * ξ l c * (j z a b * j w l c) := by
      intro j
      simp only [X, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    simp only [this]
    rw [sospec_integral_sum4 fun a b l c ↦ (sospec_integrable_mul hlaw z w a b l c).const_mul _]
    simp only [integral_const_mul, sospec_cov_translate hlaw, κ]
  have hX : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXm
  have h := sospec_posdef_fourier hX hL2 hcov hκc hκs p
  have : ∫ u, Real.cos (p ⬝ᵥ u) * κ u =
      ∑ a, ∑ b, ∑ l, ∑ c, ξ a b * ξ l c * sospecKhat μ₀ a b l c p := by
    simp only [κ, Finset.mul_sum]
    rw [sospec_integral_sum4 fun a b l c ↦ ?_]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [sospecKhat, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      ring
    · exact (sospec_integrable_mul_K hlaw hs a b l c (φ := fun z ↦ Real.cos (p ⬝ᵥ z))
        (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id))).const_mul (ξ a b * ξ l c)
        |>.congr (Filter.Eventually.of_forall fun u ↦ by ring)
  rwa [this] at h

end IntermittentField
