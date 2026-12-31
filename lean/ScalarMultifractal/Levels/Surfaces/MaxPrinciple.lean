module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.HarmonicP3
import AnomalousScaling.Exports.HomogenizationP3
import AnomalousScaling.Weighted.Basic.Affine

/-!
# The maximum principle inside a surface (proof of Lemma 7.3)

`sections/07-levels.tex:62`. A solution without forcing in an open cube which is at most `A` almost everywhere near the
boundary of the cube is at most `A` in the cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ} [NeZero d]

private theorem ae_le_of_ae_le_near_boundary {c : Vec d} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ' < ρ) {a : CoeffField d}
    (ha : IsUniformlyElliptic (Metric.ball c ρ) a) {u : H1Function (Metric.ball c ρ)}
    (hsol : ∀ φ : H10Function (Metric.ball c ρ),
      ∫ x in Metric.ball c ρ, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) = 0) {A : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Metric.ball c ρ), ρ' < ‖x - c‖ → u.toFun x ≤ A) :
    ∀ᵐ x ∂volume.restrict (Metric.ball c ρ), u.toFun x ≤ A := by
  have hU : IsOpenBoundedConvexDomain (Metric.ball c ρ) := isOpenBoundedConvexDomain_ball c hρ
  obtain ⟨m, hm, -⟩ := exists_h1_max_sub_const hU u A
  obtain ⟨χ, hχ, -, hχ1, hχs⟩ := exists_contDiff_one_on_compact_tsupport_subset (isCompact_closedBall c ρ')
    (Metric.closedBall_subset_ball hρ') Metric.isOpen_ball
  have hχc : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ) (Metric.isBounded_ball.subset hχs)
  obtain ⟨W, hW⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hχ hχc hχs ⟨m, rfl⟩
  have hm0 : MemH10 (Metric.ball c ρ) m.toFun := by
    refine memH10_of_ae_eq_h10 hU m W ?_
    filter_upwards [h] with x hx
    rw [hW]
    by_cases hxc : ‖x - c‖ ≤ ρ'
    · change m.toFun x = χ x * m.toFun x
      rw [hχ1 (Metric.mem_closedBall.2 (by rwa [dist_eq_norm])), Pi.one_apply, one_mul]
    · rw [hm]
      simp only [max_eq_right (sub_nonpos.2 (hx (not_le.1 hxc))), mul_zero]
  refine Weighted.ae_le_of_matched_trace hU ha (v := u - m) hsol ?_ fun x _ ↦ ?_
  · refine (congrArg (MemH10 (Metric.ball c ρ)) (funext fun x ↦ ?_)).mp hm0
    rw [H1Function.sub_toFun]
    exact (sub_sub_cancel _ _).symm
  · rw [H1Function.sub_toFun]
    change u.toFun x - m.toFun x ≤ A
    rw [hm]
    linarith [le_max_left (u.toFun x - A) 0]

/-- **The maximum and minimum principles.** A solution without forcing in the open cube of centre `c` and half side `ρ` which
is within `A` of the constant `b` almost everywhere near the boundary is within `A` of `b` almost everywhere. -/
theorem ae_abs_sub_le_of_near_boundary {c : Vec d} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ' < ρ) {a : CoeffField d}
    (ha : IsUniformlyElliptic (Metric.ball c ρ) a) {u : H1Function (Metric.ball c ρ)}
    (hsol : IsDivFormWeakSolutionOn a (Metric.ball c ρ) u 0) {A b : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Metric.ball c ρ), ρ' < ‖x - c‖ → |u.toFun x - b| ≤ A) :
    ∀ᵐ x ∂volume.restrict (Metric.ball c ρ), |u.toFun x - b| ≤ A := by
  have hsol' (φ : H10Function (Metric.ball c ρ)) :
      ∫ x in Metric.ball c ρ, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) = 0 := by
    rw [hsol φ]
    simp [vecDot]
  have h1 := ae_le_of_ae_le_near_boundary hρ hρ' ha hsol' (A := b + A) (h.mono fun x hx hxc ↦ by
    linarith [(abs_le.1 (hx hxc)).2])
  have h2 := ae_le_of_ae_le_near_boundary hρ hρ' ha (u := -u) (A := A - b) (fun φ ↦ by
      have e (x : Vec d) : vecDot (matVecMul (a x) ((-u).grad x)) (φ.toH1Function.grad x) =
          -vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
        rw [H1Function.neg_grad, matVecMul_neg, vecDot_neg_left]
      simp only [e, integral_neg, hsol' φ, neg_zero])
    (h.mono fun x hx hxc ↦ by
      rw [H1Function.neg_toFun]
      linarith [(abs_le.1 (hx hxc)).1])
  filter_upwards [h1, h2] with x hx1 hx2
  rw [H1Function.neg_toFun] at hx2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ScalarMultifractal.Levels.Surfaces
