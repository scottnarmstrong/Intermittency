module

public import MatrixChaos.Frozen.Defs.frob
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `funPairing`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The pairing `⟨Φ, g⟩ := ∫ Φ(x) : g(x) dx` of a matrix field with a matrix function
(`01-statements.tex:12`; `M : N = tr(Mᵗ N)`). -/
noncomputable def funPairing (Φ g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x, frob (Φ x) (g x)

end MatrixChaos
