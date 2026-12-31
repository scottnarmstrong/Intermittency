module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Prelim.Cubes.Geometry
public import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import AZCondensed.Model.Basic.Domains
import Homogenization.Ambient.HilbertFinite

/-! Scale-normalized Poincaré and the triangle inequality for cube oscillations. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

/-- Centering and adding two square-integrable functions gives the oscillation
triangle inequality. -/
theorem oscillationScaled_add_le {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] {f g : Vec d → ℝ} (j : ℤ)
    (hf : MemLp f 2 (volumeMeasureOn U)) (hg : MemLp g 2 (volumeMeasureOn U)) :
    oscillationScaled j U (fun x ↦ f x + g x) ≤
      oscillationScaled j U f + oscillationScaled j U g := by
  have havg : volumeAverage U (fun x ↦ f x + g x) = volumeAverage U f + volumeAverage U g := by
    unfold volumeAverage
    rw [integral_add (hf.integrable one_le_two) (hg.integrable one_le_two), mul_add]
  have h : (fun x ↦ f x + g x - volumeAverage U (fun x ↦ f x + g x)) =
      fun x ↦ (f x - volumeAverage U f) + (g x - volumeAverage U g) := by
    funext x
    rw [havg]
    ring
  unfold oscillationScaled
  rw [h, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (normalizedL2On_add_le (hf.sub (memLp_const _)) (hg.sub (memLp_const _))) (by positivity)

/-- A cube's scale-normalized oscillation is bounded by the volume-normalized
L² norm of its weak gradient. -/
theorem oscillationScaled_le_cube_gradient (z : Vec d) (j : ℤ)
    (u : H1Function (cube z j)) :
    oscillationScaled j (cube z j) u.toFun ≤
      unitMeanZeroPoincareConst d * d *
        normalizedL2On (cube z j) (fun x ↦ vecNorm (u.grad x)) := by
  have hlen : 0 < (3 : ℝ) ^ j := by positivity
  have hp : (eLpNorm (fun x ↦ u.toFun x - volumeAverage (cube z j) u.toFun) 2
      (volumeMeasureOn (cube z j))).toReal ≤
      unitMeanZeroPoincareConst d * (3 : ℝ) ^ j *
        ∑ i : Fin d, (eLpNorm (fun x ↦ u.grad x i) 2 (volumeMeasureOn (cube z j))).toReal := by
    revert u
    rw [Prelim.cube_eq_axisCube]
    intro u
    exact scaled_meanZero_poincare _ hlen u
  have hU := (Model.cube_isDomain z j).2.1
  let : IsFiniteMeasure (volumeMeasureOn (cube z j)) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hmem : MemLp (fun x ↦ vecNorm (u.grad x)) 2 (volumeMeasureOn (cube z j)) :=
    ((HilbertVec.ofVecL d).comp_memLp' u.grad_memVectorL2).norm
  have hc (i : Fin d) : (eLpNorm (fun x ↦ u.grad x i) 2 (volumeMeasureOn (cube z j))).toReal ≤
      (eLpNorm (fun x ↦ vecNorm (u.grad x)) 2 (volumeMeasureOn (cube z j))).toReal := by
    apply ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
    refine eLpNorm_mono (u.gradMemL2 i).aestronglyMeasurable fun x ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _)]
    exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u.grad x) i :
      |u.grad x i| ≤ ‖u.grad x‖).trans (HilbertVec.norm_le_norm_ofVec _)
  have hs : (∑ i : Fin d, (eLpNorm (fun x ↦ u.grad x i) 2 (volumeMeasureOn (cube z j))).toReal) ≤
      d * (eLpNorm (fun x ↦ vecNorm (u.grad x)) 2 (volumeMeasureOn (cube z j))).toReal := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hc i)
  unfold oscillationScaled
  have hfl : MemLp (fun x ↦ u.toFun x - volumeAverage (cube z j) u.toFun) 2
      (volumeMeasureOn (cube z j)) := u.memL2.sub (memLp_const _)
  rw [normalizedL2On_eq_toReal_eLpNorm_div hfl,
    normalizedL2On_eq_toReal_eLpNorm_div hmem]
  have hC : 0 ≤ unitMeanZeroPoincareConst d := unitMeanZeroPoincareConst_nonneg d
  calc
    _ ≤ (3 : ℝ) ^ (-j) * ((unitMeanZeroPoincareConst d * (3 : ℝ) ^ j *
        (d * (eLpNorm (fun x ↦ vecNorm (u.grad x)) 2 (volumeMeasureOn (cube z j))).toReal)) /
        Real.sqrt (volume (cube z j)).toReal) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hp.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by
      rw [zpow_neg]
      field_simp [hlen.ne']

end AZCondensed.Local.Response
