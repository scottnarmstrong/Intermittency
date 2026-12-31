module

public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Signed.Ibp.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A nonzero divergence-free test field

For `d ≥ 2` there is `v ∈ C_c^∞(ℝ^d; ℝ^d)` with `div v = 0` and `v ≠ 0`: take `v = (∂₂χ, -∂₁χ, 0, …)` for
`χ(x) = x₁ b(x)` with `b` a bump function (`sections/11-pf-comparisons.tex:11`).
-/

public section

open Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- There is a nonzero divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)` when `d ≥ 2`. -/
theorem exists_divFree_ne_zero (hd : 2 ≤ d) :
    ∃ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      (∀ x, (jacobian v x).trace = 0) ∧ v ≠ 0 := by
  let a : Fin d := ⟨0, by omega⟩
  let c : Fin d := ⟨1, by omega⟩
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x a * b x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).mul b.contDiff
  have hχc : HasCompactSupport χ := b.hasCompactSupport.mul_left
  let G : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → Fin d → ℝ := fun L i =>
    if i = a then L (EuclideanSpace.single c (1 : ℝ)) else if i = c then -L (EuclideanSpace.single a (1 : ℝ))
    else 0
  have hGa : ∀ L, G L a = L (EuclideanSpace.single c (1 : ℝ)) := fun L => by simp [G]
  have hGc : ∀ L, G L c = -L (EuclideanSpace.single a (1 : ℝ)) := fun L => by simp [G, hac.symm]
  have hGo : ∀ L i, i ≠ a → i ≠ c → G L i = 0 := fun L i h1 h2 => by simp [G, h1, h2]
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_pi.2 fun i => ?_
    by_cases h1 : i = a
    · subst h1
      simp only [hGa]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c (1 : ℝ))).contDiff
    by_cases h2 : i = c
    · subst h2
      simp only [hGc]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).contDiff.neg
    · simp only [hGo _ i h1 h2]
      exact contDiff_const
  have hdχ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hZ : ContDiff ℝ (⊤ : ℕ∞) fun z => G (fderiv ℝ χ z) := hG.comp hdχ
  refine ⟨fun z => G (fderiv ℝ χ z), hZ, ?_, ?_, ?_⟩
  · exact (hχc.fderiv ℝ).comp_left (g := G) (by ext i; simp [G])
  · intro x
    have key : ∀ w u : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun z => fderiv ℝ χ z w) x u = fderiv ℝ (fderiv ℝ χ) x u w := fun w u => by
      have := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
        ((hdχ.differentiable (by simp)) x).hasFDerivAt
      exact congrArg (fun L => L u) this.fderiv
    have hsymm := (hχ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    rw [Matrix.trace, Fintype.sum_eq_add a c hac]
    · simp only [Matrix.diag, jacobian_apply_of_differentiableAt ((hZ.differentiable (by simp)) x),
        hGa, hGc]
      rw [key, fderiv_fun_neg]
      simp only [_root_.neg_apply, key]
      rw [hsymm.eq (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single c (1 : ℝ))]
      exact add_neg_cancel _
    · rintro i ⟨h1, h2⟩
      simp [Matrix.diag, jacobian_apply_of_differentiableAt ((hZ.differentiable (by simp)) x),
        hGo _ i h1 h2]
  · intro h
    have h1 := congrFun (congrFun h 0) c
    have hb : (fun x : EuclideanSpace ℝ (Fin d) => x a) =ᶠ[nhds 0] χ := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) one_pos] with y hy
      simp [χ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    have := hb.fderiv_eq (𝕜 := ℝ)
    have hp : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => x a) 0 = EuclideanSpace.proj a :=
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := 0)).fderiv
    simp only [Pi.zero_apply, hGc] at h1
    have h2 : fderiv ℝ χ 0 (EuclideanSpace.single a (1 : ℝ)) = 1 := by
      rw [← this, hp]
      simp
    rw [h2] at h1
    norm_num at h1

end MatrixChaos
