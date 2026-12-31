module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
import MatrixChaos.Composition.NvNoise.Assemble
import MatrixChaos.Composition.NvNoise.Clean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.exists_isCompNoise`: the field `ψ` of `IsIsotropicDivFreeCov Q` is cleaned
on a null set to a field with measurable evaluations; its coordinates are realized as an isonormal
process on the closed span of the profiles `1_{[0,u)}(r) e^{(n-1/2) r} ∂^a ψ(e^r x)` in
`L²(Exp(1) ⊗ P)`, whose Kolmogorov-smooth version is the noise. -/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Non-vacuity of Definition 3.2 (not a statement of the paper): for `Q` as in Assumption 3.1 a
noise `W` as in Definition 3.2 exists. -/
theorem exists_isCompNoise (_hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : NNReal → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ IsCompNoise P W Q := by
  obtain ⟨⟨Ω, _, P, ψ, hP, hg, hc, hst, -, hs, -, hQψ, -⟩, -⟩ := hQ
  obtain ⟨N, -, hN, hNm⟩ := NvNoise.exists_measurable_null_clean hg fun ω => (hs ω).continuous
  refine NvNoise.exists_isCompNoise_of_field (X := NvNoise.cleanField N ψ)
    (NvNoise.isGaussianProcess_cleanField hN hg) (fun i x => ?_)
    (NvNoise.contDiff_cleanField hs) hNm Q fun i k x y => ?_
  · rw [integral_congr_ae (NvNoise.cleanField_ae hN i x)]
    have := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) (hg.hasGaussianLaw_eval x).integrable
    simpa [hc x] using this
  · rw [NvNoise.integral_cleanField_mul hN, NvNoise.integral_stationary_mul hst]
    exact (hQψ _ i k).symm

end MatrixChaos.Provider
