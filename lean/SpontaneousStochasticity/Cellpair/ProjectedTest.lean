module

public import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Cellpair.OpenTelescope
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summation of a projected pairing with fractional or Hölder residuals -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

/-- A projected field may be paired against any (L²) field with a geometric
rate of approximation. The two projection rates are kept separate. -/
theorem abs_integral_cellpair_projected_test_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hβ : a / 2 < β)
    {F G : Vec d → Vec d} (hF : MemVectorL2 (openCubeSet Q) F)
    (hG : MemVectorL2 (openCubeSet Q) G) {E D T : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hproj : ∀ n : ℕ,
      ‖toHilbertVectorL2OfVecField (memVectorL2_cellpair_projection Q n F)‖ ≤
        E * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (-a / 2) +
        D * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (1 - a))
    (hres : ∀ n : ℕ,
      ‖toHilbertVectorL2OfVecField (hG.sub (memVectorL2_cellpair_projection Q n G))‖ ≤
        T * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ β)
    (hnorm : ‖toHilbertVectorL2OfVecField hG‖ ≤ T) :
    let r := cubeScaleFactor Q
    |∫ x in openCubeSet Q, vecDot (F x) (G x)| ≤
      (E * r ^ (-a / 2) + D * r ^ (1 - a)) * T +
        (E * r ^ (β - a / 2) / (1 - ((3 : ℝ) ^ (β - a / 2))⁻¹) +
          D * r ^ (β + 1 - a) / (1 - ((3 : ℝ) ^ (β + 1 - a))⁻¹)) *
        ((3 : ℝ) ^ (a / 2) * T) := by
  let U := openCubeSet Q
  let r := cubeScaleFactor Q
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  let c := (3 : ℝ) ^ (a / 2)
  let A (n : ℕ) := ∫ x in U, vecDot (cubeProjectionVec Q (n + 1) F x)
    (G x - cubeProjectionVec Q n G x)
  let B := ∫ x in U, vecDot (cubeProjectionVec Q 0 F x) (cubeProjectionVec Q 0 G x)
  have hB : |B| ≤ (E * r ^ (-a / 2) + D * r ^ (1 - a)) * T := by
    have HB : B = ∫ x in U, vecDot (cubeProjectionVec Q 0 F x) (G x) := by
      have h := integral_cellpair_projection_residual_eq_zero Q 0 F G hG
      have he (x : Vec d) : vecDot (cubeProjectionVec Q 0 F x) (G x - cubeProjectionVec Q 0 G x) =
          vecDot (cubeProjectionVec Q 0 F x) (G x) -
          vecDot (cubeProjectionVec Q 0 F x) (cubeProjectionVec Q 0 G x) := by
        simp only [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right]
      simp_rw [he] at h
      rw [integral_sub (f := fun x => vecDot (cubeProjectionVec Q 0 F x) (G x))
        (g := fun x => vecDot (cubeProjectionVec Q 0 F x) (cubeProjectionVec Q 0 G x))
        (integrableOn_vecDot_of_memVectorL2 (memVectorL2_cellpair_projection Q 0 F) hG)
        (integrableOn_vecDot_of_memVectorL2 (memVectorL2_cellpair_projection Q 0 F)
          (memVectorL2_cellpair_projection Q 0 G))] at h
      exact (sub_eq_zero.mp h).symm
    rw [HB]
    have h := mul_le_mul (hproj 0) hnorm (norm_nonneg _) (by positivity)
    exact (abs_integral_cellpair_vecDot_le (memVectorL2_cellpair_projection Q 0 F) hG).trans
      (by simpa only [pow_zero, div_one] using h)
  let b₁ := β - a / 2
  let b₂ := β + 1 - a
  have hb₁ : 0 < b₁ := sub_pos.mpr hβ
  have hb₂ : 0 < b₂ := by dsimp [b₂]; linarith
  let S (n : ℕ) :=
    (E * (r / (3 : ℝ) ^ n) ^ b₁ + D * (r / (3 : ℝ) ^ n) ^ b₂) * (c * T)
  have hA (n : ℕ) : |A n| ≤ S n := by
    let rₙ := r / (3 : ℝ) ^ n
    have hrₙ : 0 < rₙ := by positivity
    have h := (abs_integral_cellpair_vecDot_le (memVectorL2_cellpair_projection Q (n + 1) F)
      (hG.sub (memVectorL2_cellpair_projection Q n G))).trans
      (mul_le_mul (hproj (n + 1)) (hres n) (norm_nonneg _) (by positivity))
    change |A n| ≤ _ at h
    refine h.trans ?_
    have hstep : cubeScaleFactor Q / (3 : ℝ) ^ (n + 1) = rₙ / 3 := by
      change cubeScaleFactor Q / (3 : ℝ) ^ (n + 1) = (cubeScaleFactor Q / (3 : ℝ) ^ n) / 3
      rw [pow_succ, div_div]
    have hbound : (3 : ℝ) ^ (-(1 - a)) ≤ c :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have he (s : ℝ) : (rₙ / 3) ^ s = rₙ ^ s * (3 : ℝ) ^ (-s) := by
      rw [Real.div_rpow hrₙ.le (by norm_num), div_eq_mul_inv, Real.rpow_neg (by norm_num)]
    rw [hstep, he, he, show -(-a / 2) = a / 2 by ring]
    change (E * (rₙ ^ (-a / 2) * c) + D * (rₙ ^ (1 - a) * (3 : ℝ) ^ (-(1 - a)))) *
      (T * rₙ ^ β) ≤ _
    refine (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hrₙ.le (1 - a))) hD))
      (mul_nonneg hT (Real.rpow_nonneg hrₙ.le _))).trans_eq ?_
    dsimp only [S]
    rw [show rₙ ^ b₁ = rₙ ^ (-a / 2) * rₙ ^ β by rw [← Real.rpow_add hrₙ]; congr 1; dsimp [b₁]; ring,
      show rₙ ^ b₂ = rₙ ^ (1 - a) * rₙ ^ β by rw [← Real.rpow_add hrₙ]; congr 1; dsimp [b₂]; ring]
    ring
  have hseries (b : ℝ) (hb : 0 < b) :
      HasSum (fun n : ℕ => (r / (3 : ℝ) ^ n) ^ b) (r ^ b / (1 - ((3 : ℝ) ^ b)⁻¹)) := by
    have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) b))
      (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hb))).mul_left (r ^ b)
    convert h using 1
    · funext n
      rw [Real.div_rpow hr.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    · ring
  let L (b : ℝ) := r ^ b / (1 - ((3 : ℝ) ^ b)⁻¹)
  have hsum : HasSum S ((E * L b₁ + D * L b₂) * (c * T)) :=
    (((hseries b₁ hb₁).mul_left E).add ((hseries b₂ hb₂).mul_left D)).mul_right (c * T)
  have ht := tendsto_cellpair_telescope_on_union Q 0 (descendantsAtDepth Q 0) (fun _ hx => hx) hF hG
  have hU := ae_eq_openCubeSet_iUnion_cellpair_descendants Q 0
  have ht' : Tendsto (fun N => B + ∑ n ∈ Finset.range N, A n) atTop
      (𝓝 (∫ x in U, vecDot (F x) (G x))) := by
    rw [setIntegral_congr_set hU]
    refine ht.congr ?_
    intro N
    simp only [zero_add]
    rw [← setIntegral_congr_set hU]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← setIntegral_congr_set hU]
    exact integral_cellpair_projection_increment_eq_residual Q n F G hG
  have habs : Tendsto (fun N => |B + ∑ n ∈ Finset.range N, A n|) atTop
      (𝓝 |∫ x in U, vecDot (F x) (G x)|) := continuous_abs.continuousAt.tendsto.comp ht'
  have hsum' := hsum.tendsto_sum_nat.const_add ((E * r ^ (-a / 2) + D * r ^ (1 - a)) * T)
  have hbound := le_of_tendsto_of_tendsto habs hsum'
    (Filter.Eventually.of_forall fun N => (show |B + ∑ n ∈ Finset.range N, A n| ≤
      |B| + |∑ n ∈ Finset.range N, A n| by
        simpa only [Real.norm_eq_abs] using norm_add_le B (∑ n ∈ Finset.range N, A n)).trans
      (add_le_add hB ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun n _ => hA n))))
  dsimp only [L, b₁, b₂, c] at hbound ⊢
  simpa only [mul_div_assoc] using hbound

end SpontaneousStochasticity.Cellpair
