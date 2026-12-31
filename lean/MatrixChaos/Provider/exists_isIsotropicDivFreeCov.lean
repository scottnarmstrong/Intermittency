module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Frozen.exists_isotropic_divFree_gaussianField

/-! Proof of `MatrixChaos.exists_isIsotropicDivFreeCov`: non-vacuity of Assumption 3.1: the covariance of a normalized
short-range Gaussian field satisfies it. -/

/-! The covariance of the normalized, short-range Gaussian field satisfies Assumption 3.1. -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Non-vacuity of Assumption 3.1. -/
theorem exists_isIsotropicDivFreeCov (hd : 2 ≤ d) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q := by
  obtain ⟨Ω, m, P, ψ, hP, hGauss, hMean, hStat, hIso, hSmooth, hDiv, ⟨R₀, hRange⟩, hEnergy⟩ :=
    exists_isotropic_divFree_gaussianField hd
  refine ⟨fun z i k => ∫ ω, ψ ω z i * ψ ω 0 k ∂P, ?_⟩
  refine ⟨⟨Ω, m, P, ψ, hP, hGauss, hMean, hStat, hIso, hSmooth, hDiv, ?_, hEnergy⟩, R₀, ?_⟩
  · intro z i k
    rfl
  · intro z hz
    ext i k
    exact hRange z hz i k

end MatrixChaos.Provider
