module

public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # The ceiling on the slopes of retained cells

*The multifractal structure*, `06-pressure.tex:161`, uses the energy on the enlarged window `V_Q` of
*Quenched intermittency*, `05-lower.tex:36–38`, to bound the affine slope on `W_Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency

/-- The affine slope on the inner window is controlled by the oscillation
on the enlarged window. -/
theorem qgood_affine_slope_sq_le {d : ℕ} (x : Vec d) (l : ℤ) (b : ℕ)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (cube x (l + 2 + b))))
    {c : ℝ} {ζ : Vec d} (hζ : IsAffineMinimizer (cube x (l + 2)) u c ζ) :
    vecNorm ζ ^ 2 ≤ 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) *
      cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) u ^ 2 := by
  let W := cube x (l + 2)
  let V := cube x (l + 2 + b)
  have hsub : W ⊆ V := chainA_cube_subset x (by omega)
  have hfit := (two_pyth (isBox_cube x (l + 2))
    (hu.mono_measure (Measure.restrict_mono hsub le_rfl)) hζ).1
  have ho := LocalStability.collar_cubeOscillation_le hsub hu
  have hcast : ((l + 2 + (b : ℤ) : ℤ) : ℝ) - ((l + 2 : ℤ) : ℝ) = b := by push_cast; ring
  rw [hcast] at ho
  have hnon : 0 ≤ cubeOscillation W (l + 2) u :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hsq := pow_le_pow_left₀ hnon ho 2
  change _ ≤ ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ)) * cubeOscillation V (l + 2 + b) u) ^ 2 at hsq
  rw [mul_pow, ← Real.rpow_mul_natCast zero_le_three,
    show (1 + (d : ℝ) / 2) * (b : ℝ) * (2 : ℕ) = (2 + (d : ℝ)) * (b : ℝ) by push_cast; ring] at hsq
  rw [← vecNorm_sq_eq_vecNormSq] at hfit
  linarith only [hfit, hsq, sq_nonneg (affineExcessScaled (l + 2) W u)]

/-- Use the Step 4 oscillation estimate, the small-cube energy budget from
Lemma 7.1, and the upper diffusivity ratio to bound the squared slope. -/
theorem qgood_slope_sq_le_of_small_cube_energy {d : ℕ} [NeZero d] (M : ABKModel d)
    (x : Vec d) (m l k : ℤ) (b : ℕ) {K Cα γ B Cσ r Mq : ℝ} (hK : 0 ≤ K)
    (hCα : 0 ≤ Cα) (hB : 0 ≤ B)
    (f : Vec d → ℝ)
    (hfit : r ^ 2 ≤ 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * Mq ^ 2)
    (hosc : sigmaBar M (l + 2) * Mq ^ 2 ≤
      B * ((∫ y in cube x (l + 2 + b), f y) / volume.real (cube x (l + 2 + b))))
    (hσ : sigmaBar M m / sigmaBar M (l + 2) ≤ Cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)))
    (henergy : (∫ y in cube x (l + 2 + b), f y) ≤
      K * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - (l + 2 + b) : ℤ) : ℝ)) *
        volume.real (cube x (l + 2 + b))) :
    r ^ 2 ≤
      (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * B * K * Cσ) *
        ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ ((γ + 2 * Cα * Real.sqrt γ) * ((m - l : ℤ) : ℝ)) := by
  let s := l + 2 + (b : ℤ)
  let δ := 2 * Cα * Real.sqrt γ
  let D := 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ))
  let Kk := K * ((k : ℝ) + 3) ^ 12
  have hV : 0 < volume.real (cube x s) := by
    rw [measureReal_def, chain_volume_cube]
    positivity
  have hsl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hsm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hscale : (3 : ℝ) ^ (δ * ((m - s : ℤ) : ℝ)) ≤ 3 ^ (δ * ((m - l : ℤ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show m - s ≤ m - l by dsimp [s]; omega))
        (by dsimp [δ]; positivity))
  have hKk : 0 ≤ Kk := by dsimp [Kk]; positivity
  have havg : (∫ y in cube x s, f y) / volume.real (cube x s) ≤
      Kk * sigmaBar M m * (3 : ℝ) ^ (δ * ((m - l : ℤ) : ℝ)) :=
    ((div_le_iff₀ hV).2 henergy).trans (mul_le_mul_of_nonneg_left hscale (mul_nonneg hKk hsm.le))
  have hMq : Mq ^ 2 ≤ B * Kk * (3 : ℝ) ^ (δ * ((m - l : ℤ) : ℝ)) *
      (sigmaBar M m / sigmaBar M (l + 2)) := by
    rw [show B * Kk * (3 : ℝ) ^ (δ * ((m - l : ℤ) : ℝ)) * (sigmaBar M m / sigmaBar M (l + 2)) =
        (B * (Kk * sigmaBar M m * (3 : ℝ) ^ (δ * ((m - l : ℤ) : ℝ)))) / sigmaBar M (l + 2) by ring,
      le_div_iff₀ hsl, mul_comm (Mq ^ 2)]
    exact hosc.trans (mul_le_mul_of_nonneg_left havg hB)
  have hδeq : (γ + 2 * Cα * Real.sqrt γ) * ((m - l : ℤ) : ℝ) =
      γ * ((m - l : ℤ) : ℝ) + δ * ((m - l : ℤ) : ℝ) := by dsimp [δ]; ring
  rw [hδeq, Real.rpow_add three_pos]
  refine hfit.trans ((mul_le_mul_of_nonneg_left (hMq.trans
    (mul_le_mul_of_nonneg_left hσ (by positivity))) (by positivity : 0 ≤ D)).trans_eq ?_)
  dsimp only [D, Kk]
  ring

end QuenchedIntermittency
