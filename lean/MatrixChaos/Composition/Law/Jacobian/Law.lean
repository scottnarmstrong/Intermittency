module

public import MatrixChaos.Composition.Law.Jacobian.Cov
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Brownian.Mesh.IncrementLaw
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Composition.NvJacobian.Indep
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The law of one Jacobian factor

An increment of the transposed Jacobians `nvJac W y` at a fixed point `y` is a centred Gaussian
matrix with covariance `(r - r') Ĉ` (`nvCov_eq_chat`), so `1 + c (J_r - J_{r'})` has the law of
`1 + (G'_{a+τ} - G'_a)` for a Brownian motion `G'` on `sl(d)` with covariance `Ĉ` and
`τ = c² (r - r')` (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- An increment of the transposed Jacobians at a point is a centred Gaussian matrix with
covariance `c² (r - r') Ĉ`. -/
theorem hasCov_nvJac_sub (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    (y : EuclideanSpace ℝ (Fin d)) {r r' : ℝ≥0} (hr : r' ≤ r) (c : ℝ) :
    HasGaussianLaw (fun ω => c • (nvJac W y r ω - nvJac W y r' ω)) P ∧
      HasCov P (fun ω => c • (nvJac W y r ω - nvJac W y r' ω))
        (fun i j k l => c ^ 2 * ((r : ℝ) - r') * chat d i j k l) := by
  have := hW.gaussian.isProbabilityMeasure
  obtain ⟨hZ, hZm⟩ := hW.gaussian_nvJac_entries y
  have hmem (u : ℝ≥0) (k l : Fin d) := hW.memLp_nvJac y u k l
  have hint (u u' : ℝ≥0) (i j k l : Fin d) :
      Integrable (fun ω => nvJac W y u ω i j * nvJac W y u' ω k l) P :=
    (hmem u i j).integrable_mul (hmem u' k l)
  have e (u u' : ℝ≥0) (i j k l : Fin d) : ∫ ω, nvJac W y u ω i j * nvJac W y u' ω k l ∂P =
      ((min u u' : ℝ≥0) : ℝ) * chat d i j k l := by
    rw [hW.integral_nvJac_mul hQ, nvCov_eq_chat hQ hC]
  refine ⟨((hW.gaussian_nvJac y).hasGaussianLaw_fun_sub (s := r) (t := r')).fun_smul c, ?_, ?_⟩
  · intro i j
    refine ⟨((hmem r i j).sub (hmem r' i j)).const_mul c |>.ae_eq (.of_forall fun ω => by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Pi.sub_apply]), ?_⟩
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub ((hmem r i j).integrable one_le_two)
      ((hmem r' i j).integrable one_le_two), hZm (r, i, j), hZm (r', i, j)]
    simp
  · funext i j k l
    simp only [covTensor, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have h : ∀ ω, c * (nvJac W y r ω i j - nvJac W y r' ω i j) *
        (c * (nvJac W y r ω k l - nvJac W y r' ω k l)) =
        c ^ 2 * (nvJac W y r ω i j * nvJac W y r ω k l - nvJac W y r ω i j * nvJac W y r' ω k l
          - (nvJac W y r' ω i j * nvJac W y r ω k l - nvJac W y r' ω i j * nvJac W y r' ω k l)) :=
      fun ω => by ring
    simp_rw [h]
    have h1 : Integrable (fun ω => nvJac W y r ω i j * nvJac W y r ω k l -
        nvJac W y r ω i j * nvJac W y r' ω k l) P := (hint r r i j k l).sub (hint r r' i j k l)
    have h2 : Integrable (fun ω => nvJac W y r' ω i j * nvJac W y r ω k l -
        nvJac W y r' ω i j * nvJac W y r' ω k l) P :=
      (hint r' r i j k l).sub (hint r' r' i j k l)
    rw [integral_const_mul, integral_sub h1 h2,
      integral_sub (hint r r i j k l) (hint r r' i j k l),
      integral_sub (hint r' r i j k l) (hint r' r' i j k l), e, e, e, e, min_self,
      min_eq_right hr, min_eq_left hr, min_self]
    ring

/-- **The law of one factor.** `1 + c (J_r - J_{r'})` has the law of `1 + (G'_{a+τ} - G'_a)` for a
Brownian motion `G'` on `sl(d)` with covariance `Ĉ`, if `τ = c² (r - r')`. -/
theorem identDistrib_one_add_nvJac_sub (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    (y : EuclideanSpace ℝ (Fin d)) {r r' : ℝ≥0} (hr : r' ≤ r) (c : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2))
    (a τ : ℝ≥0) (hτ : (τ : ℝ) = c ^ 2 * ((r : ℝ) - r')) :
    IdentDistrib (fun ω => (1 : Matrix (Fin d) (Fin d) ℝ) + c • (nvJac W y r ω - nvJac W y r' ω))
      (fun ω => 1 + (G' (a + τ) ω - G' a ω)) P P' := by
  have := hW.gaussian.isProbabilityMeasure
  have := hG'.gaussian.isProbabilityMeasure
  obtain ⟨hg, hcov⟩ := hasCov_nvJac_sub hW hQ hC y hr c
  have hcov' : HasCov P (fun ω => c • (nvJac W y r ω - nvJac W y r' ω))
      (fun i j k l => (τ : ℝ) * isoTensor d (1 / 2) (1 / 2) i j k l) := by
    rw [hτ]
    exact hcov
  have hG'g : IsGaussianProcess (E := Fin d → Fin d → ℝ) G' P' := hG'.gaussian
  have h1 := Gaussian.identDistrib_of_hasCov hg (hG'g.hasGaussianLaw_eval τ) hcov' (hG'.cov τ)
  have h2 := Brownian.Mesh.identDistrib_brownian_increment hG' (a := a) (b := a + τ) le_self_add
  rw [add_tsub_cancel_left] at h2
  exact (h1.trans h2.symm).comp (measurable_id.const_add _)

end MatrixChaos
