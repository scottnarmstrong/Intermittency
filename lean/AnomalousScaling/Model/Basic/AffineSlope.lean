module

public import Algsuperdiff.Section4.Support.AffineExcess
public import Homogenization.Sobolev.L2Ambient
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-!
# The slope of the closest affine function

AZ Definition 3.2(a) (`sections/03`) uses `∇ℓ(w, U)`, the slope of the affine function closest
to `w` in `L²(U)`. On a nonempty bounded open set the closest affine function exists
(Algsuperdiff) and is unique (parallelogram identity), so the slope is well defined.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

namespace AnomalousScaling.Model

variable {d : ℕ}

/-- The slope of the affine function closest to `w` in `L²(U)` exists and is unique. -/
theorem existsUnique_affineSlope {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (w : ScalarL2 U) :
    ∃! g : Vec d, ∃ c : ℝ, IsAffineMinimizer U w c g := by
  obtain ⟨hopen, hbdd, x, hx⟩ := hU
  -- `U` is sandwiched between two axis-parallel cubes
  obtain ⟨ε, hε, hin⟩ := Metric.isOpen_iff.1 hopen x hx
  obtain ⟨R, hR, hout⟩ := hbdd.subset_ball_lt 0 (0 : Vec d)
  have hball : ∀ (y : Vec d) (r : ℝ), 0 < r →
      Metric.ball y r = axisCube (fun i => y i - r) (2 * r) := by
    intro y r hr
    rw [ball_pi y hr, axisCube]
    refine congrArg _ (funext fun i => ?_)
    rw [Real.ball_eq_Ioo]
    ring_nf
  rw [hball x ε hε] at hin
  rw [hball 0 R hR] at hout
  have h2ε : 0 < 2 * ε := by positivity
  have h2R : 0 < 2 * R := by positivity
  have hw : MemLp w 2 (volume.restrict U) := Lp.memLp w
  have haff : ∀ (c : ℝ) (g : Vec d), MemLp (affineEval c g) 2 (volume.restrict U) :=
    fun c g => memLp_affineEval_of_sandwich h2R hopen.measurableSet hout c g
  obtain ⟨c₁, g₁, h₁⟩ :=
    exists_isAffineMinimizer_of_axisCubeSandwich h2ε h2R hopen.measurableSet hin hout w hw
  refine ⟨g₁, ⟨c₁, h₁⟩, fun g₂ ⟨c₂, h₂⟩ => ?_⟩
  -- parallelogram identity at the midpoint of two minimizers
  set cm := (c₁ + c₂) / 2 with hcm
  set gm := (2 : ℝ)⁻¹ • (g₁ + g₂) with hgm
  have hint : ∀ (c : ℝ) (g : Vec d),
      Integrable (fun y => (w y - affineEval c g y) ^ 2) (volume.restrict U) :=
    fun c g => (hw.sub (haff c g)).integrable_sq
  have hint' : Integrable (fun y => affineEval (c₁ - c₂) (g₁ - g₂) y ^ 2) (volume.restrict U) :=
    (haff _ _).integrable_sq
  have hpt : ∀ y, (w y - affineEval cm gm y) ^ 2 =
      2⁻¹ * (w y - affineEval c₁ g₁ y) ^ 2 + 2⁻¹ * (w y - affineEval c₂ g₂ y) ^ 2 -
        4⁻¹ * affineEval (c₁ - c₂) (g₁ - g₂) y ^ 2 := by
    intro y
    have hmid : affineEval cm gm y = (affineEval c₁ g₁ y + affineEval c₂ g₂ y) / 2 := by
      have : vecDot gm y = (vecDot g₁ y + vecDot g₂ y) / 2 := by
        simp only [vecDot, hgm, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [affineEval, this, hcm]
      ring
    rw [hmid, ← affineEval_sub]
    ring
  have hpar : normalizedL2On U (fun y => w y - affineEval cm gm y) ^ 2 =
      2⁻¹ * affineDistOn U w c₁ g₁ ^ 2 + 2⁻¹ * affineDistOn U w c₂ g₂ ^ 2 -
        4⁻¹ * normalizedL2On U (affineEval (c₁ - c₂) (g₁ - g₂)) ^ 2 := by
    have h12 : Integrable (fun y => 2⁻¹ * (w y - affineEval c₁ g₁ y) ^ 2 +
        2⁻¹ * (w y - affineEval c₂ g₂ y) ^ 2) (volume.restrict U) :=
      ((hint c₁ g₁).const_mul _).add ((hint c₂ g₂).const_mul _)
    simp only [affineDistOn, normalizedL2On_sq, volumeAverage, hpt]
    rw [integral_sub h12 (hint'.const_mul _),
      integral_add ((hint c₁ g₁).const_mul _) ((hint c₂ g₂).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hmin : affineDistOn U w c₁ g₁ ≤ normalizedL2On U (fun y => w y - affineEval cm gm y) :=
    h₁.trans_le (affineExcessRaw_le_affineDistOn U w cm gm)
  have heq : affineDistOn U w c₂ g₂ = affineDistOn U w c₁ g₁ := h₂.trans h₁.symm
  have hsq := pow_le_pow_left₀ (affineDistOn_nonneg _ _ _ _) hmin 2
  rw [hpar, heq] at hsq
  have hzero : normalizedL2On U (affineEval (c₁ - c₂) (g₁ - g₂)) = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith only [hsq]
  have hlb := normalizedL2On_affineEval_ge_norm_of_sandwich h2ε h2R hin hout (c₁ - c₂) (g₁ - g₂)
  rw [hzero] at hlb
  have hnorm : ‖((c₁ - c₂, g₁ - g₂) : ℝ × Vec d)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlb (lbConst_pos h2ε h2R)) (norm_nonneg _)
  exact (sub_eq_zero.1 (congrArg Prod.snd (norm_eq_zero.1 hnorm))).symm

end AnomalousScaling.Model
