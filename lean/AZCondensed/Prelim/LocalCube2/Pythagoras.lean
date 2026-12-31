module

public import AZCondensed.Prelim.AffineFit.Formula
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # Orthogonal decomposition of the cube oscillation

Adapted from `AnomalousScaling/TwoLevel/Defs/Pythagoras.lean`. The centred affine moment and the
orthogonality of the fit are already available, so only the orthogonal expansion and the exact scale
normalization are needed. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder

namespace AZCondensed.Prelim

variable {d : ℕ}

/-- Equation (3.32). The squared oscillation is the sum of the squared excess and the squared
oscillation of the affine fit, whose latter contribution is the Euclidean squared slope divided by
twelve. -/
theorem oscillationScaled_sq_eq_excess_add_affine (z : Vec d) (i : ℤ)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube z i))) :
    let U := cube z i
    let p := affineMinimizerPair U F
    let ell := affineEval p.1 p.2
    oscillationScaled i U F ^ 2 =
        affineExcessScaled i U F ^ 2 + oscillationScaled i U ell ^ 2 ∧
    affineExcessScaled i U F ^ 2 + oscillationScaled i U ell ^ 2 =
        affineExcessScaled i U F ^ 2 + vecNormSq p.2 / 12 := by
  intro U p ell
  let L : ℝ := (3 : ℝ) ^ i
  let y : Vec d := fun k ↦ z k - L / 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : U = axisCube y L := cube_eq_axisCube z i
  have hc : axisCubeCenter y L = z := by
    funext k
    simp only [axisCubeCenter_apply, y]
    ring
  have hvol : 0 < (volume U).toReal := hU ▸ volume_axisCube_toReal_pos y hL
  have hm : MeasurableSet U := hU ▸ measurableSet_axisCube y L
  obtain ⟨hcentre, _, hunique, _⟩ := affineMinimizerPair_cube_formula z i F hF
  have hmin : IsAffineMinimizer U F p.1 p.2 :=
    isAffineMinimizer_affineMinimizerPair hunique.exists
  have hmean : volumeAverage U ell = volumeAverage U F := by
    change volumeAverage U (affineEval p.1 p.2) = volumeAverage U F
    calc
      volumeAverage U (affineEval p.1 p.2) = affineEval p.1 p.2 z := by
        rw [hU, volumeAverage_axisCube_affineEval y hL, hc]
      _ = volumeAverage U F := hcentre
  let r : Vec d → ℝ := fun x ↦ F x - ell x
  let s : Vec d → ℝ := affineEval (p.1 - volumeAverage U F) p.2
  have hs (x : Vec d) : s x = ell x - volumeAverage U F := by
    dsimp [s, ell, affineEval]
    ring
  have hrL : MemLp r 2 (volume.restrict U) :=
    hF.sub (memLp_affineEval_of_sandwich hL hm hU.le p.1 p.2)
  have hsL : MemLp s 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich hL hm hU.le _ _
  have hor := volumeAverage_residual_mul_affine_eq_zero z i F hF
    (p.1 - volumeAverage U F) p.2
  change volumeAverage U (fun x ↦ r x * s x) = 0 at hor
  have hcross : ∫ x in U, r x * s x = 0 :=
    (mul_eq_zero.mp hor).resolve_left (inv_ne_zero hvol.ne')
  have hexp : (fun x ↦ (F x - volumeAverage U F) ^ 2) =
      fun x ↦ r x ^ 2 + 2 * (r x * s x) + s x ^ 2 := by
    funext x
    rw [hs]
    dsimp [r]
    ring
  have hprod : Integrable (fun x ↦ 2 * (r x * s x)) (volume.restrict U) :=
    (hrL.integrable_mul hsL).const_mul 2
  have hadd : Integrable (fun x ↦ r x ^ 2 + 2 * (r x * s x)) (volume.restrict U) :=
    hrL.integrable_sq.add hprod
  have hsq : normalizedL2On U (fun x ↦ F x - volumeAverage U F) ^ 2 =
      normalizedL2On U r ^ 2 + normalizedL2On U s ^ 2 := by
    rw [normalizedL2On_sq, normalizedL2On_sq, normalizedL2On_sq, hexp, volumeAverage,
      volumeAverage, volumeAverage, integral_add hadd hsL.integrable_sq, integral_add hrL.integrable_sq hprod, integral_const_mul,
      hcross, mul_zero, add_zero, mul_add]
  have hres : affineExcessRaw U F = normalizedL2On U r := hmin.symm
  have hell : (fun x ↦ ell x - volumeAverage U ell) = s := by
    funext x
    rw [hmean, hs]
  constructor
  · rw [oscillationScaled, affineExcessScaled, oscillationScaled, hell, hres,
      mul_pow, mul_pow, mul_pow, hsq, mul_add]
  · have hscentre : s z = 0 := by
      rw [hs]
      exact sub_eq_zero.mpr hcentre
    have hs2 : normalizedL2On U s ^ 2 = L ^ 2 / 12 * vecNormSq p.2 := by
      rw [normalizedL2On_sq, hU]
      change volumeAverage (axisCube y L)
        (fun x ↦ affineEval (p.1 - volumeAverage U F) p.2 x ^ 2) = _
      rw [volumeAverage_axisCube_affineEval_sq y hL, hc]
      change s z ^ 2 + _ = _
      rw [hscentre, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    have hscale : (3 : ℝ) ^ (-i) * L = 1 := by
      dsimp only [L]
      rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
    rw [oscillationScaled, hell, mul_pow, hs2]
    congr 1
    calc
      ((3 : ℝ) ^ (-i)) ^ 2 * (L ^ 2 / 12 * vecNormSq p.2) =
          ((3 : ℝ) ^ (-i) * L) ^ 2 * vecNormSq p.2 / 12 := by ring
      _ = vecNormSq p.2 / 12 := by rw [hscale]; ring

end AZCondensed.Prelim
