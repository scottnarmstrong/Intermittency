module

public import AZCondensed.Prelim.Fractional.Norms
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-! # Scaling the fractional forcing seminorm to a unit cube -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch01 AZCondensed.Prelim
open scoped ENNReal Pointwise

namespace AZCondensed.Local.OneCube

/-- The order-(1/4) normalized fractional seminorm acquires a factor
`r^(1/4)` under affine pullback. The mean subtraction leaves it invariant. -/
theorem fracSeminorm_quarter_pullback_unit {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (g : Vec d → Vec d) (m : Vec d) :
    fracSeminorm (1 / 4) (cube 0 0) (fun x ↦ g (r • x + z) - m) =
      ENNReal.ofReal (r ^ (1 / 4 : ℝ)) *
        fracSeminorm (1 / 4) (translateSet z (r • cube 0 0)) g := by
  rw [fracSeminorm_sub_const]
  let U := cube (0 : Vec d) 0
  let Q := translateSet z (r • U)
  let T := fun x : Vec d ↦ r • x + z
  let ρ := ENNReal.ofReal r
  let b := ENNReal.ofReal ((r ^ d)⁻¹)
  have hρ : ρ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hρt : ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hb : b = ρ ^ (-(d : ℝ)) := by
    dsimp only [b, ρ]
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le,
      ENNReal.rpow_neg, ENNReal.rpow_natCast]
  have hmap : Measure.map T (volume.restrict U) = b • volume.restrict Q := by
    change Measure.map ((fun x : Vec d ↦ x + z) ∘ fun x ↦ r • x) _ = _
    have ht : Measurable (fun x : Vec d ↦ x + z) := measurable_add_const z
    rw [← Measure.map_map ht (measurable_const_smul r), map_smul_volume_restrict hr,
      Measure.map_smul (hf := ht.aemeasurable),
      (measurePreserving_addRight_restrict_translateSet z (r • U)).map_eq]
  have hT : MeasurableEmbedding T :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight z)).measurableEmbedding
  have hchange (K : Vec d → ℝ≥0∞) :
      (∫⁻ x in U, K (T x)) = b * ∫⁻ x in Q, K x := by
    rw [← hT.lintegral_map, hmap, lintegral_smul_measure, smul_eq_mul]
  have hv : volume U = 1 := by
    have hvol : (volume U).toReal = 1 := by
      change (volume (cube (0 : Vec d) 0)).toReal = 1
      rw [volume_cube_toReal]
      norm_num
    have hf : volume U ≠ ∞ := (ENNReal.toReal_pos_iff.1 (hvol ▸ zero_lt_one)).2.ne
    rw [← ENNReal.ofReal_toReal hf, hvol, ENNReal.ofReal_one]
  have hb0 : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos hr _))
  have hbt : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hQ : (volume Q)⁻¹ = b := by
    have h := hchange (fun _ ↦ 1)
    rw [setLIntegral_const, setLIntegral_const, one_mul, one_mul, hv] at h
    have hh := congrArg (fun x : ℝ≥0∞ ↦ b⁻¹ * x) h
    change b⁻¹ * 1 = b⁻¹ * (b * volume Q) at hh
    rw [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, one_mul] at hh
    rw [← hh, inv_inv]
  let e : ℝ := d + 2 * (1 / 4 : ℝ)
  let K := fun (x y : Vec d) ↦ ENNReal.ofReal (vecNormSq (g x - g y)) *
    ENNReal.ofReal (euclideanDist x y) ^ (-e)
  have hk (x y : Vec d) :
      ENNReal.ofReal (vecNormSq (g (T x) - g (T y))) *
        ENNReal.ofReal (euclideanDist x y) ^ (-e) =
        ρ ^ e * K (T x) (T y) := by
    have hdist : euclideanDist (T x) (T y) = r * euclideanDist x y := by
      change euclideanNorm (r • x + z - (r • y + z)) = r * euclideanNorm (x-y)
      rw [add_sub_add_right_eq_sub, ← smul_sub, euclideanNorm_smul, abs_of_pos hr]
    unfold K
    rw [hdist, ENNReal.ofReal_mul hr.le,
      ENNReal.mul_rpow_of_ne_top hρt ENNReal.ofReal_ne_top]
    have hcancel : ρ ^ e * ρ ^ (-e) = 1 := by
      rw [← ENNReal.rpow_add _ _ hρ hρt, add_neg_cancel, ENNReal.rpow_zero]
    calc
      _ = ENNReal.ofReal (vecNormSq (g (T x) - g (T y))) *
          ((ρ ^ e * ρ ^ (-e)) * ENNReal.ofReal (euclideanDist x y) ^ (-e)) := by
        rw [hcancel, one_mul]
      _ = _ := by ac_rfl
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hkfin : ρ ^ e ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he hρt
  have hfactor (x : Vec d) :
      (∫⁻ y in U, ρ ^ e * K (T x) (T y)) = (ρ ^ e * b) * ∫⁻ y in Q, K (T x) y := by
    rw [lintegral_const_mul' _ _ hkfin, hchange, mul_assoc]
  have hscalar : (ρ ^ e * b) * b = (ρ ^ (2 * (1 / 4 : ℝ))) * b := by
    nth_rw 1 [hb]
    rw [← ENNReal.rpow_add _ _ hρ hρt]
    congr 2
    dsimp [e]
    ring
  change fracSeminorm (1 / 4) U (fun x ↦ g (T x)) =
    ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * fracSeminorm (1 / 4) Q g
  unfold fracSeminorm
  rw [hv, inv_one, one_mul, hQ, ← ENNReal.ofReal_rpow_of_pos hr]
  change _ = ρ ^ (1 / 4 : ℝ) * (b * ∫⁻ x in Q, ∫⁻ y in Q, K x y) ^ (1 / 2 : ℝ)
  have he' : ρ ^ (1 / 4 : ℝ) = (ρ ^ (2 * (1 / 4 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [he', ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g (T x) - g (T y))) *
    ENNReal.ofReal (euclideanDist x y) ^ (-e)) ^ (1 / 2 : ℝ) = _
  simp_rw [hk, hfactor]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hkfin hbt),
    hchange (fun x ↦ ∫⁻ y in Q, K x y), ← mul_assoc, hscalar, mul_assoc]

end AZCondensed.Local.OneCube
