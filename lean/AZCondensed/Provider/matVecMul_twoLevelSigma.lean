module

import AZCondensed.Model.Solution.SlopeLinearity
public import AZCondensed.Frozen.Defs.twoLevelSigma

/-! Proof of the theorem `matVecMul_twoLevelSigma`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

/-- The matrix acts on every loading by the corresponding affine-fit slope. -/
theorem matVecMul_twoLevelSigma (M : ABKModel d) (m L₁ c : ℤ) (z z' : Vec d)
    (hS : cube z L₁ ⊆ cube 0 m) (hD : cube z' c ⊆ cube z L₁) (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLevelSigma M m L₁ c z z' ω) ξ =
      affineSlope z' c (twoLevelDifference M m L₁ z ω ξ) :=
  by
    refine matVecMul_of_linear_columns (fun ζ ↦ affineSlope z' c (twoLevelDifference M m L₁ z ω ζ)) ?_ ξ
    refine fun a ζ η ↦ affineSlope_linear (cube z L₁) z' c hD _ ?_ ?_ a ζ η
    · exact fun ζ ↦ ((harmonicCubeFun_memLp M 0 m ω ζ).mono_measure (Measure.restrict_mono hS le_rfl)).sub
        (harmonicCubeFun_memLp M z L₁ ω _)
    · intro a ζ η
      have h1 := ae_mono (Measure.restrict_mono hS le_rfl) (harmonicCubeFun_lin M 0 m ω a ζ η)
      have h2 := harmonicCubeFun_lin M z L₁ ω a (matVecMul (freshPairMatrix M 0 z m L₁ ω) ζ)
        (matVecMul (freshPairMatrix M 0 z m L₁ ω) η)
      filter_upwards [h1, h2] with x h1 h2
      simp only [twoLevelDifference, Pi.sub_apply, matVecMul_smul_add]
      rw [h1, h2]; ring

end

end AZCondensed.Provider
