module

public import Homogenization.Sobolev.H1.BasicLemmas
public import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.AxisCubeHarmonicCovariance

/-! # Mean of a compact test on a cube -/

public section

namespace SpontaneousStochasticity.FcNorms

open Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem cubeLpNorm_two_eq_scale (Q : TriadicCube d) (f : Vec d → ℝ) :
    cubeLpNorm Q 2 f =
      (ENNReal.ofReal (cubeVolume Q)⁻¹ ^ ((2 : ℝ≥0∞).toReal⁻¹ : ℝ)).toReal *
        (eLpNorm f 2 (volumeMeasureOn (openCubeSet Q))).toReal := by
  unfold cubeLpNorm
  rw [normalizedCubeMeasure, eLpNorm_smul_measure_of_ne_zero_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet, smul_eq_mul, ENNReal.toReal_mul]
  congr 2
  norm_num

/-- The mean of a compact smooth scalar test is controlled by its normalized
coordinate gradient norms, with the cube side length as scaling factor. -/
theorem abs_cubeAverage_compactTest_le [NeZero d] {Q : TriadicCube d} {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openCubeSet Q) :
    |cubeAverage Q φ| ≤ unitDirichletPoincareConst d * cubeScaleFactor Q *
      ∑ i : Fin d, cubeLpNorm Q 2 (fun x => fderiv ℝ φ x (basisVec i)) := by
  let w := H10Function.ofContDiff (isOpen_openCubeSet Q) hφ hc hs
  have hw : w.toH1Function.toFun = φ := rfl
  have hm : MemLp φ 2 (normalizedCubeMeasure Q) :=
    hw ▸ w.toH1Function.memL2_normalizedCubeMeasure
  have hconst : MemLp (fun _ : Vec d => (1 : ℝ)) 2 (normalizedCubeMeasure Q) :=
    memLp_const _
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := inferInstance
  have hav := abs_cubeAverage_mul_le_mul_cubeLpNorm_of_holderConjugate
    Q 2 2 φ (fun _ => 1) hm hconst
  have hav' : |cubeAverage Q φ| ≤ cubeLpNorm Q 2 φ := by
    simpa only [mul_one, cubeLpNorm_const Q 2 (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0),
      norm_one] using hav
  refine hav'.trans ?_
  let K := (ENNReal.ofReal (cubeVolume Q)⁻¹ ^ ((2 : ℝ≥0∞).toReal⁻¹ : ℝ)).toReal
  have hwP : ∀ v : H10Function (openCubeSet Q),
      (eLpNorm v.toH1Function.toFun 2 (volumeMeasureOn (openCubeSet Q))).toReal ≤
        unitDirichletPoincareConst d * cubeScaleFactor Q *
          ∑ i : Fin d,
            (eLpNorm (fun x => v.toH1Function.grad x i) 2
              (volumeMeasureOn (openCubeSet Q))).toReal := by
    rw [CubeCalderonZygmund.openCubeSet_eq_axisCube_triadicCube]
    exact scaled_dirichlet_poincare _ ((zpow_pos (by norm_num : (0 : ℝ) < 3) Q.scale))
  simp_rw [cubeLpNorm_two_eq_scale, ← Finset.mul_sum]
  change K * _ ≤ _ * (K * _)
  rw [mul_left_comm (unitDirichletPoincareConst d * cubeScaleFactor Q)]
  exact mul_le_mul_of_nonneg_left (hwP w) ENNReal.toReal_nonneg

end SpontaneousStochasticity.FcNorms
