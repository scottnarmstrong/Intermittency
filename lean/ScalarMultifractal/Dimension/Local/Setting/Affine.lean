module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The oscillation of a difference and the affine approximation (Section 5.4)

Source: `sections/05-dimension.tex:144-147`, the first inequality of (e.dm.cmp.rem). The identity
(e.dm.pyth) is AZ's `TwoLevel.two_pyth`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- An affine function is square integrable on a cube. -/
theorem memLp_affineEval (c : ℝ) (ζ : Vec d) (x : Vec d) (i : ℤ) :
    MemLp (affineEval c ζ) 2 (volume.restrict (cube x i)) := by
  obtain ⟨hdom, -, hfin, -⟩ := compare_cube_domain x i
  have : IsFiniteMeasure (volume.restrict (cube x i)) := isFiniteMeasure_restrict.2 hfin
  have hc : Continuous (affineEval c ζ) := by unfold affineEval vecDot; fun_prop
  obtain ⟨C, hC⟩ := (cube_isDomain x i).2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hdom.isOpen.measurableSet fun y hy ↦ hC y (subset_closure hy))

/-- **`M(W; u - F) ≤ E(u, W) + M(W; F - ℓ)`** on a cube `W = x + □_i`, for every affine function `ℓ`
with the slope of the affine function closest to `u` in `L²(W)`. -/
theorem cubeOscillation_sub_le_excess_add (x : Vec d) (i : ℤ) {u F : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube x i))) (hF : MemLp F 2 (volume.restrict (cube x i)))
    {c : ℝ} {ζ : Vec d} (hmin : IsAffineMinimizer (cube x i) u c ζ) (c' : ℝ) :
    cubeOscillation (cube x i) i (fun y ↦ u y - F y) ≤
      affineExcessScaled i (cube x i) u +
        cubeOscillation (cube x i) i (fun y ↦ F y - affineEval c' ζ y) := by
  obtain ⟨hdom, -, hfin, hvol⟩ := compare_cube_domain x i
  have : IsFiniteMeasure (volume.restrict (cube x i)) := isFiniteMeasure_restrict.2 hfin
  have hpos : 0 < (volume (cube x i)).toReal := by rw [hvol]; positivity
  have hℓ (a : ℝ) := memLp_affineEval a ζ x i
  -- the oscillation of `u - ℓ_u` is at most its norm, which is the excess
  have h1 : cubeOscillation (cube x i) i (fun y ↦ u y - affineEval c ζ y) ≤
      affineExcessScaled i (cube x i) u := by
    rw [affineExcessScaled, ← hmin]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have h := compare_average_sq_sub_le hpos.ne' hfin (hu.sub (hℓ c)) 0
    simp only [Pi.sub_apply, sub_zero] at h
    exact h
  -- the two affine functions differ by a constant
  have h2 : cubeOscillation (cube x i) i (fun y ↦ F y - affineEval c ζ y) =
      cubeOscillation (cube x i) i (fun y ↦ F y - affineEval c' ζ y) := by
    have hint : Integrable (fun y ↦ F y - affineEval c' ζ y) (volume.restrict (cube x i)) :=
      (hF.sub (hℓ c')).integrable one_le_two
    have hs : (fun y ↦ F y - affineEval c ζ y) = fun y ↦ (F y - affineEval c' ζ y) - (c - c') := by
      funext y
      unfold affineEval
      ring
    have hav : volumeAverage (cube x i) (fun y ↦ (F y - affineEval c' ζ y) - (c - c')) =
        volumeAverage (cube x i) (fun y ↦ F y - affineEval c' ζ y) - (c - c') := by
      rw [volumeAverage, volumeAverage, integral_sub hint (integrable_const _), setIntegral_const,
        measureReal_def, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hpos.ne']
    unfold cubeOscillation
    rw [hs, hav]
    simp only [sub_sub_sub_cancel_right]
  have h3 := FirstOrder.osa_cubeOscillation_sub_le x i (hu.sub (hℓ c)) (hF.sub (hℓ c))
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h3
  exact h3.trans (add_le_add h1 h2.le)

end ScalarMultifractal.Dimension.Local
