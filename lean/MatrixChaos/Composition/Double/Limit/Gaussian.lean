module

public import MatrixChaos.Composition.NvJacobian.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Composition.Instance.GaussianSpatial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The transposed Jacobians at finitely many points form a Gaussian process

The entries `∂_k (W_u)_l (x_i)`, `1 ≤ i ≤ m`, are jointly centred Gaussian across the points, times and
indices (`sections/07-pf-composition.tex:71`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The entries of the transposed Jacobians at the points `x i` form a Gaussian process. -/
theorem IsCompNoise.gaussian_nvJac_joint (hW : IsCompNoise P W Q) {m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsGaussianProcess (fun (q : ℝ≥0 × Fin m × Fin d × Fin d) ω =>
      nvJac W (x q.2.1) q.1 ω q.2.2.1 q.2.2.2) P := by
  have := hW.gaussian.isProbabilityMeasure
  have hc : IsGaussianProcess (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) =>
      fun ω => W p.1.1 ω p.2 p.1.2) P :=
    (hW.gaussian.comp_right (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) => (p.1.1, p.2))).comp_left
      (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) => PiLp.proj 2 (fun _ : Fin d => ℝ) p.1.2)
  have hm (p : ℝ≥0 × Fin d) (z : EuclideanSpace ℝ (Fin d)) : ∫ ω, W p.1 ω z p.2 ∂P = 0 := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) p.2
    change ∫ ω, L (W p.1 ω z) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hW.gaussian.hasGaussianLaw_eval (p.1, z)).integrable,
      hW.centred, map_zero]
  have hs (p : ℝ≥0 × Fin d) (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun z => W p.1 ω z p.2) :=
    (contDiff_piLp 2).mp (hW.smooth p.1 ω) p.2
  obtain ⟨hg, -⟩ := compGaussian_iteratedFDeriv hc hm hs 1
  refine (hg.comp_right (fun q : ℝ≥0 × Fin m × Fin d × Fin d =>
    (((q.1, q.2.2.2), fun _ : Fin 1 => EuclideanSpace.single q.2.2.1 (1 : ℝ)), x q.2.1))).congr
    fun q => .of_forall fun ω => ?_
  exact (hW.nvJac_apply' _ _ ω _ _).symm

end MatrixChaos
