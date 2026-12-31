module

public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Sobolev.Foundations.MeanZero
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Poincaré on the physical expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

/-- The box Poincaré estimate with the normalized volume convention of
sections/05-contraction.tex:245 and 276. -/
theorem exists_omission_box_poincare (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      let U := openCube z r
      ∀ u : H1Function U,
        normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤
          C * r * ∑ i, normalizedL2On U (fun x => u.grad x i) := by
  let C := 1 + unitMeanZeroPoincareConst d
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (unitMeanZeroPoincareConst_nonneg d)
  refine ⟨C, hC, ?_⟩
  intro z r hr U u
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.mpr
    ((Classical.volume_openCube_side z hr).trans_ne ENNReal.ofReal_ne_top)
  have he : U = axisCube (fun i => z i - r / 2) r := by
    change openCube z r = _
    unfold openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  have hv : 0 < (volume U).toReal := by
    change 0 < (volume (openCube z r)).toReal
    rw [Classical.volume_openCube_side _ hr, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have H (V : Set (Vec d)) (h : V = axisCube (fun i => z i - r / 2) r)
      [IsFiniteMeasure (volumeMeasureOn V)] (g : H1Function V) :
      (eLpNorm g.subAverage.toFun 2 (volumeMeasureOn V)).toReal ≤
        unitMeanZeroPoincareConst d * r * ∑ i, (eLpNorm (fun x => g.grad x i) 2 (volumeMeasureOn V)).toReal := by
    subst V
    exact scaled_meanZero_poincare _ hr g
  have h := H U he u
  have hz : u.subAverage.toFun = fun x => u.toFun x - volumeAverage U u.toFun :=
    funext fun x => H1Function.subAverage_apply u x
  rw [← hz, normalizedL2On_eq_toReal_eLpNorm_div u.subAverage.memL2]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hv)).2
  simp_rw [toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hv (u.gradMemL2 _)] at h
  rw [← Finset.mul_sum] at h
  refine h.trans ?_
  have hsum : 0 ≤ ∑ i, normalizedL2On U (fun x => u.grad x i) :=
    Finset.sum_nonneg fun _ _ => normalizedL2On_nonneg _ _
  calc
    _ ≤ C * r * (Real.sqrt (volume U).toReal * ∑ i, normalizedL2On U (fun x => u.grad x i)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hr.le)
        (mul_nonneg (Real.sqrt_nonneg _) hsum)
    _ = _ := by ring

end SpontaneousStochasticity.Omit
