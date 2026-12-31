module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform quadratic Taylor remainder for compactly supported tests -/

public section

open Set

namespace MatrixChaos

private theorem angularDynkin_taylor_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x v : E) {B : ℝ} (hB : 0 ≤ B)
    (hess : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ g) (x + t • v) - fderiv ℝ (fderiv ℝ g) x‖ ≤ B) :
    ‖g (x + v) - g x - fderiv ℝ g x v - fderiv ℝ (fderiv ℝ g) x v v / 2‖ ≤
      B * ‖v‖ ^ 2 := by
  let z : ℝ → E := fun t => x + t • v
  let a := fderiv ℝ g x v
  let b := fderiv ℝ (fderiv ℝ g) x v v
  let D : ℝ → ℝ := fun t => fderiv ℝ g (z t) v - a - t * b
  let R : ℝ → ℝ := fun t => g (z t) - g x - t * a - t ^ 2 * (b / 2)
  have hg₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg₂ : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hz (t : ℝ) : HasDerivAt z v t := by
    simpa only [z, one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hD (t : ℝ) : HasDerivAt D
      ((fderiv ℝ (fderiv ℝ g) (z t) - fderiv ℝ (fderiv ℝ g) x) v v) t := by
    have h := (hg₂ (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
    have h' := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h
    have h'' : HasDerivAt (fun r => fderiv ℝ g (z r) v)
        (fderiv ℝ (fderiv ℝ g) (z t) v v) t := h'
    change HasDerivAt (fun r => fderiv ℝ g (z r) v - a - r * b)
      ((fderiv ℝ (fderiv ℝ g) (z t) - fderiv ℝ (fderiv ℝ g) x) v v) t
    rw [sub_apply, sub_apply]
    exact (h''.sub_const a).sub (hasDerivAt_mul_const b)
  have hR (t : ℝ) : HasDerivAt R (D t) t := by
    have h := (hg₁ (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
    change HasDerivAt (fun r => g (z r) - g x - r * a - r ^ 2 * (b / 2))
      (fderiv ℝ g (z t) v - a - t * b) t
    have hpoly : HasDerivAt (fun r : ℝ => r ^ 2 * (b / 2)) (t * b) t := by
      convert (((hasDerivAt_id' t).pow 2).mul_const (b / 2)) using 1
      ring
    exact ((h.sub_const (g x)).sub (hasDerivAt_mul_const a)).sub hpoly
  have hD0 : D 0 = 0 := by simp [D, a, z]
  have hR0 : R 0 = 0 := by simp [R, z]
  have hR1 : R 1 = g (x + v) - g x - fderiv ℝ g x v -
      fderiv ℝ (fderiv ℝ g) x v v / 2 := by simp [R, z, a, b]
  have hDb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(fderiv ℝ (fderiv ℝ g) (z t) - fderiv ℝ (fderiv ℝ g) x) v v‖ ≤ B * ‖v‖ ^ 2 := by
    let L := fderiv ℝ (fderiv ℝ g) (z t) - fderiv ℝ (fderiv ℝ g) x
    calc
      ‖L v v‖ ≤ ‖L v‖ * ‖v‖ := (L v).le_opNorm v
      _ ≤ (‖L‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg _)
      _ ≤ B * ‖v‖ ^ 2 := by
        rw [mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_right (hess t (Ico_subset_Icc_self ht)) (sq_nonneg _)
  rw [← hR1, ← sub_zero (R 1), ← hR0]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hR t).hasDerivWithinAt) ?_
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ => (hD r).hasDerivWithinAt) hDb t (Ico_subset_Icc_self ht)
  rw [hD0, sub_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hB (sq_nonneg _)) ht.2.le)

/-- The quadratic Taylor remainder admits a bound by an arbitrarily small multiple of the
quadratic term plus a cubic error, uniformly in the base point. -/
theorem angularDynkin_taylor_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hcomp : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : E,
      ‖g (x + v) - g x - fderiv ℝ g x v - fderiv ℝ (fderiv ℝ g) x v v / 2‖ ≤
        (ε + C * ‖v‖) * ‖v‖ ^ 2 := by
  let H : E → (E →L[ℝ] (E →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ g)
  have hK : HasCompactSupport H := (hcomp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hH : Continuous H := hgrad.continuous_fderiv one_ne_zero
  have hu : UniformContinuous H := hK.uniformContinuous_of_continuous hH
  have hb : ∃ M : ℝ, ∀ x : E, ‖H x‖ ≤ M :=
    HasCompactSupport.exists_bound_of_continuous (f := H) hK hH
  obtain ⟨M, hM⟩ := hb
  let : PseudoMetricSpace (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    SeminormedAddGroup.toPseudoMetricSpace
  obtain ⟨δ, hδ, hmod⟩ := (Metric.uniformContinuous_iff (f := H)).mp hu ε hε
  let C := 2 * max M 0 / δ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x v
  have hB : 0 ≤ ε + C * ‖v‖ := add_nonneg hε.le (mul_nonneg hC (norm_nonneg _))
  refine angularDynkin_taylor_segment hg x v hB ?_
  intro t ht
  have hv : ‖x + t • v - x‖ ≤ ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  change ‖H (x + t • v) - H x‖ ≤ ε + C * ‖v‖
  by_cases hvδ : ‖v‖ < δ
  · have hdist : dist (x + t • v) x < δ := by rw [dist_eq_norm]; exact hv.trans_lt hvδ
    have hh := hmod hdist
    rw [dist_eq_norm (H (x + t • v)) (H x)] at hh
    exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hC (norm_nonneg _)))
  · have htop : 2 * max M 0 ≤ C * ‖v‖ := by
      calc
        _ = C * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hvδ) hC
    refine (norm_sub_le (H (x + t • v)) (H x)).trans ?_
    have hMx := (hM x).trans (le_max_left M 0)
    have hMv := (hM (x + t • v)).trans (le_max_left M 0)
    linarith only [hMx, hMv, htop, hε]

end MatrixChaos
