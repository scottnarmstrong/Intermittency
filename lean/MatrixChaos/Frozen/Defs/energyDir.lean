module

public import MatrixChaos.Frozen.Defs.IsSymPosRadon

/-! # `energyDir`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:465, 475` and `sections/12-spectra.tex:17-22`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `e · 𝓜 e` for the `Sym₊(d)`-valued measure `𝓜(dx) = Π(x) ν(dx)` (`IsSymPosRadon ν Π`):
the measure with density `e · Π(x) e` with respect to `ν = tr 𝓜` (`01-statements.tex:465`, `12-spectra.tex:17`). -/
noncomputable def energyDir (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (_h𝓜 : IsSymPosRadon ν dens) (e : Fin d → ℝ) (_he : e ⬝ᵥ e = 1) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ν.withDensity fun x => ENNReal.ofReal (e ⬝ᵥ (dens x *ᵥ e))

end MatrixChaos
