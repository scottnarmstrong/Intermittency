module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import ScalarMultifractal.Dimension.Local.Setting.Affine

/-! # The slope on a window and the oscillation on a smaller cube (Lemma 9.9, Step 3)

Source: `sections/09-thin.tex:108`. If `ζ` is the slope of the affine function closest to `w` on a
cube `W` and `R ⊆ W` is a cube of a smaller scale, then `|ζ|` is at most a constant times
`M(R; w) + A E(w, W)`, where `A` depends on the ratio of the scales. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The slope of an affine function is bounded by its oscillation. -/
private theorem vecNorm_le_oscillation_affine (x : Vec d) (k : ℤ) (c : ℝ) (ζ : Vec d) :
    vecNorm ζ ≤ 14 * cubeOscillation (cube x k) k (affineEval c ζ) := by
  have hF := Dimension.Local.memLp_affineEval c ζ x k
  have h := FirstOrder.osa_vecNorm_affineSlope_le x k hF
  have hmin : IsAffineMinimizer (cube x k) (hF.toLp _) c ζ := by
    have h0 : affineDistOn (cube x k) (hF.toLp (affineEval c ζ)) c ζ = 0 := by
      have h1 : volumeAverage (cube x k) (fun y ↦ (hF.toLp (affineEval c ζ) y - affineEval c ζ y) ^ 2) = 0 := by
        rw [volumeAverage, integral_eq_zero_of_ae, mul_zero]
        filter_upwards [hF.coeFn_toLp] with y hy
        rw [hy, sub_self, Pi.zero_apply, zero_pow two_ne_zero]
      rw [affineDistOn, normalizedL2On, h1, Real.sqrt_zero]
    refine le_antisymm (h0.le.trans (affineExcessRaw_nonneg _ _)) ?_
    exact csInf_le ⟨0, affineDistSet_nonneg _ _⟩ ⟨(c, ζ), rfl⟩
  rwa [← (eq_affineSlope_iff (cube x k) (TwoLevel.isBox_cube x k).affineDomain (hF.toLp _) ζ).2 ⟨c, hmin⟩] at h

/-- **The slope on `W` from the oscillation on `R`.** -/
theorem vecNorm_slope_le {x y : Vec d} {k j : ℤ} (hR : cube y j ⊆ cube x k) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x k))) {c : ℝ} {ζ : Vec d}
    (hmin : IsAffineMinimizer (cube x k) F c ζ) :
    vecNorm ζ ≤ 14 * (cubeOscillation (cube y j) j F +
      (3 : ℝ) ^ (k - j) * Real.sqrt (((3 : ℝ) ^ (k - j)) ^ d) * affineExcessScaled k (cube x k) F) := by
  have hℓ := Dimension.Local.memLp_affineEval c ζ x k
  have hr : Measure.restrict volume (cube y j) ≤ Measure.restrict volume (cube x k) :=
    Measure.restrict_mono hR le_rfl
  have h1 : cubeOscillation (cube x k) k (fun z ↦ F z - affineEval c ζ z) ≤
      affineExcessScaled k (cube x k) F := by
    have h := Dimension.Local.cubeOscillation_sub_le_excess_add x k hF hℓ hmin c
    have h0 : cubeOscillation (cube x k) k (fun z ↦ affineEval c ζ z - affineEval c ζ z) = 0 := by
      simp [cubeOscillation, normalizedL2On, volumeAverage]
    rwa [h0, add_zero] at h
  have h2 := TwoLevel.cubeOscillation_le_of_subset_box (TwoLevel.isBox_cube x k) (TwoLevel.isBox_cube y j)
    hR (hF.sub hℓ)
  have e : (volume (cube x k)).toReal / (volume (cube y j)).toReal = ((3 : ℝ) ^ (k - j)) ^ d := by
    rw [TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube, ← div_pow, ← zpow_sub₀ (by norm_num)]
  rw [e] at h2
  have h3 := FirstOrder.osa_cubeOscillation_sub_le y j (hF.mono_measure hr)
    ((hF.sub hℓ).mono_measure hr)
  simp only [Pi.sub_apply, sub_sub_cancel] at h3
  refine (vecNorm_le_oscillation_affine y j c ζ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact h3.trans (add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))))

end ScalarMultifractal.Thin.Trees
