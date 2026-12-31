module

public import AZCondensed.Prelim.Cubes.Geometry
public import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderSlope
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # Orthogonality of the affine least-squares fit

Adapted from `AnomalousScaling/TwoLevel/Defs/Pythagoras.lean`. The best affine fit is the existing
ABK affine minimizer on a cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder

namespace AZCondensed.Prelim

variable {d : ℕ}

/-- Equation (3.31). The residual of the best affine approximation is orthogonal to every affine
function. -/
theorem volumeAverage_residual_mul_affine_eq_zero (z : Vec d) (i : ℤ)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube z i)))
    (c' : ℝ) (g' : Vec d) :
    let p := affineMinimizerPair (cube z i) F
    volumeAverage (cube z i) (fun x ↦ (F x - affineEval p.1 p.2 x) * affineEval c' g' x) = 0 := by
  intro p
  let U := cube z i
  have hU : U = axisCube (fun j ↦ z j - (3 : ℝ) ^ i / 2) ((3 : ℝ) ^ i) :=
    cube_eq_axisCube z i
  have hpos : 0 < (volume U).toReal := by rw [hU]; exact volume_axisCube_toReal_pos _ (by positivity)
  have hmeas : MeasurableSet U := by rw [hU]; exact measurableSet_axisCube _ _
  have hside : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
  have hmin : IsAffineMinimizer U F p.1 p.2 := by
    obtain ⟨c, g, hcg⟩ := exists_isAffineMinimizer_of_axisCubeSandwich hside hside hmeas
      (le_of_eq hU.symm) (le_of_eq hU) F hF
    exact isAffineMinimizer_affineMinimizerPair ⟨(c, g), hcg⟩
  have haff (c : ℝ) (g : Vec d) : MemLp (affineEval c g) 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich hside hmeas (le_of_eq hU) c g
  let r : Vec d → ℝ := fun x ↦ F x - affineEval p.1 p.2 x
  let s : Vec d → ℝ := affineEval c' g'
  have hr : MemLp r 2 (volume.restrict U) := hF.sub (haff _ _)
  have hs : MemLp s 2 (volume.restrict U) := haff _ _
  let A := ∫ x in U, r x * s x
  let B := ∫ x in U, s x ^ 2
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * B - 2 * t * A := by
    have hle : affineDistOn U F p.1 p.2 ≤ affineDistOn U F (p.1 + t * c') (p.2 + t • g') :=
      hmin.le.trans (affineExcessRaw_le_affineDistOn U F _ _)
    have h2 := pow_le_pow_left₀ (affineDistOn_nonneg _ _ _ _) hle 2
    rw [affineDistOn, affineDistOn, normalizedL2On_sq, normalizedL2On_sq, volumeAverage,
      volumeAverage] at h2
    have h3 := le_of_mul_le_mul_left h2 (inv_pos.2 hpos)
    have hexp : (fun x ↦ (F x - affineEval (p.1 + t * c') (p.2 + t • g') x) ^ 2) =
        fun x ↦ r x ^ 2 - 2 * t * (r x * s x) + t ^ 2 * s x ^ 2 := by
      funext x
      have h : affineEval (p.1 + t * c') (p.2 + t • g') x =
          affineEval p.1 p.2 x + t * s x := by
        change p.1 + t * c' + dotProduct (p.2 + t • g') x =
          p.1 + dotProduct p.2 x + t * (c' + dotProduct g' x)
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      rw [h]
      dsimp [r]
      ring
    have hcross : Integrable (fun x ↦ 2 * t * (r x * s x)) (volume.restrict U) :=
      (hr.integrable_mul hs).const_mul (2 * t)
    have hdiff : Integrable (fun x ↦ r x ^ 2 - 2 * t * (r x * s x)) (volume.restrict U) :=
      hr.integrable_sq.sub hcross
    have hlast : Integrable (fun x ↦ t ^ 2 * s x ^ 2) (volume.restrict U) :=
      hs.integrable_sq.const_mul _
    rw [hexp, integral_add hdiff hlast,
      integral_sub hr.integrable_sq hcross, integral_const_mul, integral_const_mul] at h3
    change (∫ x in U, r x ^ 2) ≤ (∫ x in U, r x ^ 2) - 2 * t * A + t ^ 2 * B at h3
    linarith only [h3]
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hB1 : 0 < B + 1 := by linarith only [hB]
  have h := hquad (A / (B + 1))
  have heq : (A / (B + 1)) ^ 2 * B - 2 * (A / (B + 1)) * A =
      -(A ^ 2 * (B + 2) / (B + 1) ^ 2) := by
    field_simp
    ring
  rw [heq, neg_nonneg, div_le_iff₀ (pow_pos hB1 2), zero_mul] at h
  have hA2 : A ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left h (by linarith only [hB])
  have hA : A = 0 := sq_eq_zero_iff.1 (le_antisymm hA2 (sq_nonneg _))
  change (volume U).toReal⁻¹ * A = 0
  rw [hA, mul_zero]

end AZCondensed.Prelim
