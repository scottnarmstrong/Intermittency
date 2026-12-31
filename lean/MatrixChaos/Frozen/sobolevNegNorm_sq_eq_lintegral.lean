module

import MatrixChaos.Provider.sobolevNegNorm_sq_eq_lintegral
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `sobolevNegNorm_sq_eq_lintegral`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Characterization of `sobolevNegNorm` (not a statement of the paper; it ties the dual form to the
formula of `01-statements.tex:12`): for `s > 0` and a matrix function `g` with integrable and
square-integrable entries, `‖g‖²_{H^{-s}} = ∫ (1 + 4π²|ξ|²)^{-s} ∑_ij |𝓕 g_ij(ξ)|² dξ`, which is
`(2π)^{-d} ∫ (1 + |ξ|²)^{-s} |ĝ(ξ)|_F² dξ` in the normalization of `01-statements.tex:12`. -/
theorem sobolevNegNorm_sq_eq_lintegral {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg1 : ∀ i j, Integrable (fun x => g x i j)) (hg2 : ∀ i j, MemLp (fun x => g x i j) 2) :
    sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g) ^ 2 =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        ∑ i, ∑ j, ‖FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin d) => ((g x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
  by exact MatrixChaos.Provider.sobolevNegNorm_sq_eq_lintegral hs hg1 hg2

end MatrixChaos
