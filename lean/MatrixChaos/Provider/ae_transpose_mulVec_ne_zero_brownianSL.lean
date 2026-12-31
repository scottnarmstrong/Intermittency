module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Det.SL
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proof of `MatrixChaos.ae_transpose_mulVec_ne_zero_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.10, first sentence (the part outside the Itô characterization): for
`ξ ≠ 0`, almost surely `η_t = 𝐅_tᵗ ξ ≠ 0` for every `t ≥ 0` (for every continuous version of
`𝐅`). -/
theorem ae_transpose_mulVec_ne_zero_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω)ᵀ *ᵥ ξ ≠ 0 := by
  filter_upwards [Brownian.ae_forall_det_brownianSL_eq_one hd hG hY] with ω hω
  intro t hz
  have hunit : IsUnit (Y t ω)ᵀ := (isUnit_iff_isUnit_det _).2 (by
    rw [det_transpose, hω t]
    exact isUnit_one)
  exact hξ (mulVec_injective_iff_isUnit.mpr hunit (hz.trans (mulVec_zero _).symm))

end MatrixChaos.Provider
