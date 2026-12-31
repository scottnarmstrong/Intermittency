module

import IntermittentField.Provider.signedGradient_curl_free
public import IntermittentField.Frozen.Defs.signedGradientPairing

/-! # `signedGradient_curl_free`

Source: *The intermittent field*, `sections/01-statements.tex:186`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(c) (`01-statements.tex:186`): the columns of `M_γ = b_γ⁻¹ J⁰₀` are curl-free in `D`:
`⟨(J⁰₀ e_k)_i, ∂_j φ⟩ = ⟨(J⁰₀ e_k)_j, ∂_i φ⟩` for every `φ ∈ C_c^∞(D)` (the factor `b_γ⁻¹` is a
nonzero scalar). It holds for every realization (`J⁰₀ = ∇u⁰₀` in `D` by construction). -/
theorem signedGradient_curl_free [NeZero d] (ω : ℤ → ShellField d) (k i j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    signedGradientPairing ω (fun x ↦ Matrix.single i k (fderiv ℝ φ x (EuclideanSpace.single j 1))) =
      signedGradientPairing ω (fun x ↦ Matrix.single j k (fderiv ℝ φ x (EuclideanSpace.single i 1))) :=
  by exact IntermittentField.Provider.signedGradient_curl_free ω k i j φ hφ hφc hφD

end

end IntermittentField
