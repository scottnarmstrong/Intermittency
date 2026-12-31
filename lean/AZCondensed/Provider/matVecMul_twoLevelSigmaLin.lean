module

import AZCondensed.Model.Solution.SlopeLinearity
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin

/-! Proof of the theorem `matVecMul_twoLevelSigmaLin`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise BigOperators

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

/-- The matrix acts on every loading by the corresponding affine-fit slope. -/
theorem matVecMul_twoLevelSigmaLin (M : ABKModel d) (m L₁ c : ℤ) (z z' : Vec d)
    (hS : cube z L₁ ⊆ cube 0 m) (hD : cube z' c ⊆ cube z L₁) (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLevelSigmaLin M m L₁ c z z' ω) ξ =
      affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω ξ) :=
  by
    refine matVecMul_of_linear_columns (fun ζ ↦ affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω ζ)) ?_ ξ
    refine fun a ζ η ↦ affineSlope_linear (cube z L₁) z' c hD _ ?_ ?_ a ζ η
    · intro ζ
      have h1 : MemLp (freshSolutionFun M 0 m (m - c).toNat ω ζ) 2 (volume.restrict (cube 0 m)) :=
        (vecDot_memLp_cube ζ 0 m).add (Lp.memLp _)
      have h2 : MemLp (freshSolutionFun M z L₁ (L₁ - c).toNat ω ζ) 2 (volume.restrict (cube z L₁)) :=
        (vecDot_memLp_cube ζ z L₁).add (Lp.memLp _)
      exact ((h1.mono_measure (Measure.restrict_mono hS le_rfl)).sub h2).sub (vecDot_memLp_cube _ z L₁)
    · intro a ζ η
      have h1 := ae_mono (Measure.restrict_mono hS le_rfl) (freshSolutionFun_lin M 0 m (m - c).toNat ω a ζ η)
      have h2 := freshSolutionFun_lin M z L₁ (L₁ - c).toNat ω a ζ η
      filter_upwards [h1, h2] with x h1 h2
      simp only [twoLevelFreshDifference, matVecMul_smul_add]
      rw [h1, h2, show a • matVecMul (freshPairMatrix M 0 z m L₁ ω) ζ +
          matVecMul (freshPairMatrix M 0 z m L₁ ω) η - (a • ζ + η) =
        a • (matVecMul (freshPairMatrix M 0 z m L₁ ω) ζ - ζ) +
          (matVecMul (freshPairMatrix M 0 z m L₁ ω) η - η) by rw [smul_sub]; abel, vecDot_smul_add_left]
      ring

end

end AZCondensed.Provider
