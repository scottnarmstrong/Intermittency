module

import MatrixChaos.Provider.integral_radialHarmonic_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.radialHarmonic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_radialHarmonic_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:189`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.10, last assertion: `E[g(𝐅_tᵗ ξ)] = E[g(𝐅_t ξ)] = e^{A_d(p, j) t} g(ξ)` for
every `t ≥ 0`, with `g` as in `angularGenerator_radialHarmonic` and `ξ ≠ 0`. -/
theorem integral_radialHarmonic_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) {ξ : Fin d → ℝ}
    (hξ : ξ ≠ 0) (t : ℝ≥0) :
    Integrable (fun ω => radialHarmonic p h ((brownianSL hG t ω)ᵀ *ᵥ ξ)) P ∧
      Integrable (fun ω => radialHarmonic p h (brownianSL hG t ω *ᵥ ξ)) P ∧
      ∫ ω, radialHarmonic p h ((brownianSL hG t ω)ᵀ *ᵥ ξ) ∂P =
        ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P ∧
      ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P =
        Real.exp (angularEigenvalue d p j * t) * radialHarmonic p h ξ :=
  by exact MatrixChaos.Provider.integral_radialHarmonic_brownianSL hd hG p hh hξ t

end MatrixChaos
