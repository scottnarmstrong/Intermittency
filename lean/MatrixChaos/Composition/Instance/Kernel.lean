module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
import MatrixChaos.Composition.Instance.GaussianSpatial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Regularity and parity of the kernel of Assumption 3.1 (`01-statements.tex:209–212`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The covariance of the smooth Gaussian field is smooth. -/
theorem IsIsotropicDivFreeCov.contDiff (hQ : IsIsotropicDivFreeCov Q) :
    ContDiff (F := Fin d → Fin d → ℝ) ℝ (⊤ : ℕ∞) Q := by
  obtain ⟨⟨Ω, mΩ, P, ψ, hP, hg, hm, _, _, hs, _, hcov, _⟩, _⟩ := hQ
  let X (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) := ψ ω x i
  have hg' : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P :=
    (hg.comp_right (fun p : Fin d × EuclideanSpace ℝ (Fin d) => p.2)).comp_left
      (fun p => ContinuousLinearMap.proj p.1)
  have hc (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, X i x ω ∂P = 0 := by
    change ∫ ω, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) (ψ ω x) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hg.hasGaussianLaw_eval x).integrable, hm, map_zero]
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => Matrix.of.symm (Q z))
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => ?_
  have h := compGaussian_contDiff_integral_mul hg' hc
    (fun i ω => contDiff_pi.mp (hs ω) i) i (hg'.hasGaussianLaw_eval (k, 0)).memLp_two
  convert h using 1
  exact funext fun z => hcov z i k

/-- The covariance vanishes outside a compact set. -/
theorem IsIsotropicDivFreeCov.hasCompactSupport (hQ : IsIsotropicDivFreeCov Q) :
    HasCompactSupport Q := by
  obtain ⟨R, hR⟩ := hQ.2
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    (isClosed_tsupport Q) (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall)
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hR x h.le))

private theorem compKernel_even (hQ : IsIsotropicDivFreeCov Q)
    (z : EuclideanSpace ℝ (Fin d)) : Q (-z) = Q z := by
  obtain ⟨⟨Ω, mΩ, P, ψ, _, _, _, _, hi, _, _, hcov, _⟩, _⟩ := hQ
  classical
  let R : Matrix (Fin d) (Fin d) ℝ := -1
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp [R]
  have hRx (x : EuclideanSpace ℝ (Fin d)) : Matrix.toEuclideanLin Rᵀ x = -x := by
    simp [R, Matrix.toLpLin_one]
  ext i k
  have h := ((hi R hR).comp
    (u := fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f z i * f 0 k) (by fun_prop)).integral_eq
  simpa only [Function.comp_apply, hRx, neg_zero, R, Matrix.neg_mulVec, Matrix.one_mulVec,
    Pi.neg_apply, neg_mul_neg, ← hcov] using h

/-- Reflection through the origin preserves the covariance. -/
theorem IsIsotropicDivFreeCov.even (_hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (z : EuclideanSpace ℝ (Fin d)) : Q (-z) = Q z :=
  compKernel_even hQ z

/-- Every first-order derivative of the covariance vanishes at the origin. -/
theorem IsIsotropicDivFreeCov.fderiv_apply_zero (hQ : IsIsotropicDivFreeCov Q) (i k : Fin d) :
    fderiv ℝ (fun z => Q z i k) 0 = 0 := by
  let f (z : EuclideanSpace ℝ (Fin d)) := Q z i k
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k
  have hD := (hf.differentiable (by simp) 0).hasFDerivAt
  have hneg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => -z)
      (-ContinuousLinearMap.id ℝ _) 0 := (hasFDerivAt_id _).neg
  have hn : HasFDerivAt (f ∘ fun z => -z) ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ _)) 0 :=
    (show HasFDerivAt f (fderiv ℝ f 0) (-(0 : EuclideanSpace ℝ (Fin d))) by
      rw [neg_zero]; exact hD).comp 0 hneg
  have he : f ∘ (fun z : EuclideanSpace ℝ (Fin d) => -z) = f := by
    exact funext fun z => congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i k) (compKernel_even hQ z)
  have hn' : HasFDerivAt f ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ _)) 0 := by
    exact Eq.mp (congrArg (fun g => HasFDerivAt g
      ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ _)) 0) he) hn
  change fderiv ℝ f 0 = 0
  ext v
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L v) (hD.unique hn')
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  change fderiv ℝ f 0 v = 0
  linarith


end MatrixChaos
