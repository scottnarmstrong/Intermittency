module

public import MatrixChaos.Frozen.Defs.jacobian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Theorem 3.15(d)(2): a divergence-free test field supported in a given open set

For `U` open and nonempty and `d ≥ 2` there is a nonzero `w = (∂₂g, −∂₁g, 0, …)`, `g ∈ C_c^∞(U)`,
which is smooth, compactly supported in `U` and divergence-free (`01-statements.tex:451-454`). -/

public section

namespace IntermittentField.NotSep

variable {d : ℕ}

private theorem eq_zero_of_fderiv_apply_eq_zero {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) (h : ∀ x, fderiv ℝ g x v = 0) : g = 0 := by
  funext x
  have hconst : ∀ t : ℝ, g (x + t • v) = g x := fun t ↦ by
    have hd : Differentiable ℝ fun t : ℝ ↦ g (x + t • v) := fun t ↦
      ((hg.differentiable (by simp)).differentiableAt).comp t
        ((differentiableAt_const x).add (differentiableAt_id.smul_const v))
    have := is_const_of_deriv_eq_zero hd (fun t ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have h2 := ((hg.differentiable (by simp)) (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
      exact h2.deriv.trans (h _)) t 0
    simpa using this
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := (R + ‖x‖ + 1) / ‖v‖ with ht
  have hnot : x + t • v ∉ tsupport g := fun hmem ↦ by
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖t • v‖ = R + ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg, ht, div_mul_cancel₀ _ hvpos.ne']
      exact div_nonneg (by linarith [norm_nonneg x, (norm_nonneg (x + t • v)).trans h1]) hvpos.le
    have h3 := norm_sub_norm_le (t • v) (-x)
    rw [sub_neg_eq_add, add_comm, norm_neg] at h3
    linarith
  rw [← hconst t]
  exact image_eq_zero_of_notMem_tsupport hnot

/-- The divergence-free witness: `w = (∂₂g, −∂₁g, 0, …)` for a bump `g` in `U`. -/
theorem exists_divFree_witness (hd : 2 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ U ∧ (∀ x, (MatrixChaos.jacobian w x).trace = 0) ∧ w ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ b x) := b.contDiff
  have hgs : HasCompactSupport (fun x ↦ b x) := b.hasCompactSupport
  have hgU : tsupport (fun x ↦ b x) ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  let A : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i₀).comp (ContinuousLinearMap.apply ℝ ℝ e₁) -
    (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i₁).comp (ContinuousLinearMap.apply ℝ ℝ e₀)
  have hA : ∀ φ i, A φ i = (if i = i₀ then φ e₁ else 0) - (if i = i₁ then φ e₀ else 0) := by
    intro φ i
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;> simp [A, h0, h1, Pi.single_apply]
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ b x with hg
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hgc.fderiv_right (by simp)
  have hw : ∀ x, fderiv ℝ (fun y ↦ A (fderiv ℝ g y)) x =
      A.comp (fderiv ℝ (fderiv ℝ g) x) := fun x ↦
    (A.hasFDerivAt.comp x ((hfd.differentiable (by simp)) x).hasFDerivAt).fderiv
  refine ⟨fun x ↦ A (fderiv ℝ g x), A.contDiff.comp hfd, (hgs.fderiv ℝ).comp_left A.map_zero,
    (tsupport_comp_subset A.map_zero (fderiv ℝ g)).trans ((tsupport_fderiv_subset ℝ).trans hgU),
    fun x ↦ ?_, fun h0 ↦ ?_⟩
  · have hsymm := (hgc.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have : ∀ i, MatrixChaos.jacobian (fun y ↦ A (fderiv ℝ g y)) x i i =
        (if i = i₀ then fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) e₁ else 0) -
          (if i = i₁ then fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) e₀ else 0) :=
      fun i ↦ by simp [MatrixChaos.jacobian, hw, hA]
    simp only [Matrix.trace, Matrix.diag_apply, this, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sub_eq_zero.2 (hsymm.eq e₀ e₁)
  · have h1 : g = 0 := by
      refine eq_zero_of_fderiv_apply_eq_zero hgc hgs (v := e₁) ?_ fun x ↦ ?_
      · simp [e₁]
      · have := congrFun (congrFun h0 x) i₀
        simpa [hA, hne] using this
    have := congrFun h1 x₀
    simp [hg, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at this

end IntermittentField.NotSep
