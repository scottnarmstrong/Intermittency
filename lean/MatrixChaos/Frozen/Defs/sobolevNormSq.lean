module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `sobolevNormSq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The squared `H^s` norm of a matrix test function,
`‖Φ‖²_{H^s} = ∫ (1 + 4π²|ξ|²)^s ∑_ij |𝓕Φ_ij(ξ)|² dξ` (Mathlib's Fourier transform; this is
`(2π)^{-d} ∫ (1 + |ξ|²)^s |Φ̂(ξ)|_F² dξ` in the normalization of `01-statements.tex:12`). -/
noncomputable def sobolevNormSq (s : ℝ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2

end MatrixChaos
