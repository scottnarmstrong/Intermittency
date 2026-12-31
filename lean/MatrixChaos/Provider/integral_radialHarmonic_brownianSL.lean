module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.radialHarmonic
import MatrixChaos.Angular.Eigen.Exp
import MatrixChaos.Angular.Regularity.Radial
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL

/-! Proof of `MatrixChaos.integral_radialHarmonic_brownianSL`: the first half from
`integral_radialHarmonic_brownianSL_eq_exp`, the transposed half from the equality in law of `𝐅_tᵗ`
and `𝐅_t` (`identDistrib_transpose_brownianSL`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem integral_radialHarmonic_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) {ξ : Fin d → ℝ}
    (hξ : ξ ≠ 0) (t : ℝ≥0) :
    Integrable (fun ω => radialHarmonic p h ((brownianSL hG t ω)ᵀ *ᵥ ξ)) P ∧
      Integrable (fun ω => radialHarmonic p h (brownianSL hG t ω *ᵥ ξ)) P ∧
      ∫ ω, radialHarmonic p h ((brownianSL hG t ω)ᵀ *ᵥ ξ) ∂P =
        ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P ∧
      ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P =
        Real.exp (angularEigenvalue d p j * t) * radialHarmonic p h ξ := by
  obtain ⟨hi, heq⟩ := integral_radialHarmonic_brownianSL_eq_exp hd hG p hh hξ t
  have hid := identDistrib_transpose_brownianSL hd hG t
  have hu : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => radialHarmonic p h (M *ᵥ ξ) :=
    (measurable_radialHarmonic p hh).comp (Measurable.of_eval fun i => by
      simp only [mulVec, dotProduct]
      fun_prop)
  have hc := hid.comp hu
  exact ⟨hc.integrable_iff.2 hi, hi, hc.integral_eq, heq⟩

end MatrixChaos.Provider
