module

public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Prelim.Shell.Solution

/-! # Symmetry of the Dirichlet solution operator (`08-separation.tex:42-53`, Lemma 10.2)

For `U` bounded open, the gradient `T h = ∇F(U, 0, h; I)` of the Dirichlet solution is a self-adjoint
contraction of `L²(U; ℝ^d)`. Consequently `⟪h, ∇F(U, 0, jξ; I)⟫ = ∫_U (jξ)·T h`, the pairing of the
shell with a deterministic field used to move expectations through the solution map. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling AnomalousScaling.Fresh
open Algsuperdiff.Frozen.Assumptions
open scoped RealInnerProductSpace

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- The solution operator `T h = ∇F(U, 0, h; I)` is a self-adjoint contraction, and
`∇F(U, 0, jξ; I) = T(jξ)`. -/
theorem qidir_exists_solutionOperator (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
    ∃ T : HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U, ‖T‖ ≤ 1 ∧
      (∀ f h : HilbertVectorL2 U, ⟪h, T f⟫ = ⟪f, T h⟫) ∧
      ∀ (j : ShellField d) (ξ : Vec d), oneShellGrad hU j ξ = T (oneShellForcing hU.2.1 j ξ) := by
  obtain ⟨T, hT1, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  refine ⟨T, hT1, fun f h ↦ ?_, fun j ξ ↦ (hT _).symm⟩
  have h1 := AnomalousScaling.Prelim.Shell.solutionZeroTrace_id_inner hU (isUniformlyElliptic_one U) f
    (solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0 (hilbertVectorL2ToVectorL2 h))
  have h2 := AnomalousScaling.Prelim.Shell.solutionZeroTrace_id_inner hU (isUniformlyElliptic_one U) h
    (solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0 (hilbertVectorL2ToVectorL2 f))
  rw [← hT, ← hT] at h1 h2
  rw [real_inner_comm] at h2
  linarith only [h1, h2]

end QuenchedIntermittency.Separation
