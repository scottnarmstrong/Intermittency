module

public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
import AZCondensed.Model.Solution.SlopeLinearity

/-! # Evaluation of the two-level slope difference on a boundary direction -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem freshSolution_memLp (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemL2On (cube z m) (freshSolutionFun M z m g ω ξ) :=
  (vecDot_memLp_cube ξ z m).add (Lp.memLp _)

/-- The matrices defined by their columns act by taking the affine slope of
the corresponding residual in the given direction. -/
theorem twoLevel_slope_error_mulVec (M : ABKModel d) (m L c : ℤ) (z x : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (hx : cube x c ⊆ cube z L)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLevelSigma M m L c z x ω - twoLevelSigmaLin M m L c z x ω) ξ =
      affineSlope x c (twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ) := by
  let A := freshPairMatrix M 0 z m L ω
  let u := harmonicCubeFun M 0 m ω
  let v := harmonicCubeFun M z L ω
  let f := freshSolutionFun M 0 m (m - c).toNat ω
  let g := freshSolutionFun M z L (L - c).toNat ω
  let W := twoLevelDifference M m L z ω
  let F := twoLevelFreshDifference M m L c z ω
  let G := fun η ↦ W η - F η
  have hW (η : Vec d) : MemL2On (cube z L) (W η) :=
    (memL2On_mono hS (harmonicCubeFun_memLp M 0 m ω η)).sub
      (harmonicCubeFun_memLp M z L ω _)
  have hF (η : Vec d) : MemL2On (cube z L) (F η) :=
    ((memL2On_mono hS (freshSolution_memLp M 0 m (m - c).toNat ω η)).sub
      (freshSolution_memLp M z L (L - c).toNat ω η)).sub (vecDot_memLp_cube _ z L)
  have hlin (a : ℝ) (η η' : Vec d) :
      G (a • η + η') =ᵐ[volume.restrict (cube z L)] fun y ↦ a * G η y + G η' y := by
    have hu := ae_restrict_of_ae_restrict_of_subset hS (harmonicCubeFun_lin M 0 m ω a η η')
    have hv := harmonicCubeFun_lin M z L ω a (matVecMul A η) (matVecMul A η')
    have hf := ae_restrict_of_ae_restrict_of_subset hS (freshSolutionFun_lin M 0 m (m - c).toNat ω a η η')
    have hg := freshSolutionFun_lin M z L (L - c).toNat ω a η η'
    have hη : matVecMul A (a • η + η') - (a • η + η') =
        a • (matVecMul A η - η) + (matVecMul A η' - η') := by
      rw [matVecMul_smul_add, smul_sub]
      abel
    filter_upwards [hu, hv, hf, hg] with y h₁ h₂ h₃ h₄
    change u (a • η + η') y - v (matVecMul A (a • η + η')) y -
        (f (a • η + η') y - g (a • η + η') y -
          vecDot (matVecMul A (a • η + η') - (a • η + η')) y) =
      a * (u η y - v (matVecMul A η) y - (f η y - g η y - vecDot (matVecMul A η - η) y)) +
        (u η' y - v (matVecMul A η') y - (f η' y - g η' y - vecDot (matVecMul A η' - η') y))
    dsimp only [u, v, f, g]
    rw [hη, matVecMul_smul_add, h₁, h₂, h₃, h₄, vecDot_smul_add_left]
    ring
  have hcol (η : Vec d) : affineSlope x c (G η) = affineSlope x c (W η) - affineSlope x c (F η) := by
    -- Use linearity of the integral in the explicit slope formula.
    have hi (j : Fin d) : MemLp (fun y : Vec d ↦ y j - x j) 2 (volume.restrict (cube x c)) := by
      have hdom := Model.cube_isDomain x c
      let : IsFiniteMeasure (volume.restrict (cube x c)) :=
        isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
      have he : (fun y : Vec d ↦ y j - x j) = fun y ↦ vecDot (Pi.single j 1) y - x j := by
        funext y
        rw [vecDot_single_left]
      rw [he]
      exact (vecDot_memLp_cube _ _ _).sub (memLp_const _)
    ext j
    have hw : Integrable (fun y ↦ W η y * (y j - x j)) (volume.restrict (cube x c)) :=
      (memL2On_mono hx (hW η)).integrable_mul (hi j)
    have hf : Integrable (fun y ↦ F η y * (y j - x j)) (volume.restrict (cube x c)) :=
      (memL2On_mono hx (hF η)).integrable_mul (hi j)
    change (12 * (3 : ℝ) ^ (-2 * c)) * ((volume (cube x c)).toReal⁻¹ *
        ∫ y in cube x c, (W η y - F η y) * (y j - x j)) =
      (12 * (3 : ℝ) ^ (-2 * c)) * ((volume (cube x c)).toReal⁻¹ *
        ∫ y in cube x c, W η y * (y j - x j)) -
      (12 * (3 : ℝ) ^ (-2 * c)) * ((volume (cube x c)).toReal⁻¹ *
        ∫ y in cube x c, F η y * (y j - x j))
    simp_rw [sub_mul]
    rw [integral_sub hw hf]
    ring
  have hmatrix : twoLevelSigma M m L c z x ω - twoLevelSigmaLin M m L c z x ω =
      fun i j ↦ affineSlope x c (G (Pi.single j 1)) i := by
    ext i j
    exact (congrFun (hcol (Pi.single j 1)) i).symm
  rw [hmatrix]
  exact matVecMul_of_linear_columns (fun η ↦ affineSlope x c (G η))
    (affineSlope_linear _ x c hx G (fun η ↦ (hW η).sub (hF η)) hlin) ξ

end AZCondensed.TwoLevel
