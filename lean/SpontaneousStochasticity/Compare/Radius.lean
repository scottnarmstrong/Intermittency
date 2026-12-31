module

public import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.EuclideanProjection.CompactTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Positivity of the comparison clipping radius -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization MeasureTheory EuclideanProjection
open scoped ENNReal InnerProductSpace Topology

private theorem comparison_nonzero_compact_gradient {d : ℕ} (hd : 2 ≤ d) :
    ∃ (φ : Vec d → ℝ) (i : Fin d), ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧ fderiv ℝ φ 0 (basisVec i) = 1 := by
  let i : Fin d := ⟨0, by omega⟩
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  obtain ⟨u, _, hu, hdiff, _, h0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (x := (0 : Vec d)) Filter.univ_mem
  let φ (x : Vec d) := u x * L x
  have huv : HasCompactSupport φ :=
    show HasCompactSupport (u * (L : Vec d → ℝ)) from hu.mul_right
  have hφ : HasFDerivAt φ L 0 := by
    have hu' := hdiff.differentiable (by simp) (0 : Vec d)
    have hprod := hu'.hasFDerivAt.mul L.hasFDerivAt
    simp only [map_zero, h0, one_smul, zero_smul, add_zero] at hprod
    exact hprod
  refine ⟨φ, i, hdiff.mul L.contDiff, huv, ?_⟩
  rw [hφ.fderiv]
  simp [L, basisVec]

/-- The spatial L⁶⁴ projection is nonzero, as can be tested on a smooth
compactly supported gradient. -/
theorem comparison_euclideanProjection64_norm_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ‖euclideanGradientProjection64 hd‖ := by
  obtain ⟨φ, i, hφ, hcs, hi⟩ := comparison_nonzero_compact_gradient hd
  let G (x : Vec d) : HilbertVec d :=
    HilbertVec.ofVec (fun j => fderiv ℝ φ x (basisVec j))
  have hGc : Continuous G :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
      (continuous_pi fun j => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hGs : HasCompactSupport G := by
    apply (hcs.fderiv (𝕜 := ℝ)).mono'
    intro x hx
    by_contra hn
    apply hx
    have hz : fderiv ℝ φ x = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
    simp [G, hz]
    rfl
  have h₂ : MemLp G 2 volume := hGc.memLp_of_hasCompactSupport hGs
  have h₆₄ : MemLp G 64 volume := hGc.memLp_of_hasCompactSupport hGs
  let f : SpatialVectorL2 d := h₂.toLp G
  let F : SpatialVectorL64 d := h₆₄.toLp G
  let Q := euclideanGradientProjection d
  by_contra hn
  have hz : euclideanGradientProjection64 hd = 0 := norm_eq_zero.mp
    (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
  have hq : Q f = 0 := by
    have hq' := euclideanGradientProjection64_ae_eq hd F f
      (h₆₄.coeFn_toLp.trans h₂.coeFn_toLp.symm)
    rw [hz, zero_apply] at hq'
    exact Lp.ext hq'.symm
  have htest := integral_projectionResidual_div_eq_zero f φ hφ hcs
  rw [hq, sub_zero] at htest
  have hf : (∫ x, ∑ j : Fin d, f x j * fderiv ℝ φ x (basisVec j) ∂volume) =
      ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [HilbertVec.inner_def]
    change f x = G x at hx
    rw [hx]
    rfl
  have hf0 : f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hf.symm.trans htest))
  have hG0 : G = 0 := by
    have hzero : (⇑f : Vec d → HilbertVec d) =ᵐ[volume] 0 := by
      rw [hf0]
      exact Lp.coeFn_zero _ _ _
    exact Measure.eq_of_ae_eq (μ := volume) (h₂.coeFn_toLp.symm.trans hzero) hGc continuous_const
  have hcoord := congrArg (fun g : Vec d → HilbertVec d => g 0 i) hG0
  change fderiv ℝ φ 0 (basisVec i) = 0 at hcoord
  exact one_ne_zero (hi.symm.trans hcoord)

/-- Positivity of the source radius follows from the actual Euclidean operator. -/
theorem comparisonRadius_pos_of_dimension {d : ℕ} (hd : 2 ≤ d) :
    0 < comparisonRadius hd :=
  comparisonRadius_pos hd (comparison_euclideanProjection64_norm_pos hd)

end SpontaneousStochasticity.Compare
