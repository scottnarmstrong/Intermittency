module

public import Homogenization.Sobolev.Fractional.ContinuousInterpolation.AllDimensionalComposition
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.RootScaleControl
import Mathlib.Algebra.Field.GeomSum

/-! # The fractional interpolation estimate on the unit cube

The coarse and fine scale estimates for the continuous K-functional are summed
on opposite sides of the chosen triadic scale. -/

public section

open Homogenization MeasureTheory
open scoped ENNReal

namespace AZCondensed.Prelim

private theorem frac_geometric_coarse {a A : ℝ} (ha : 1 < a) (m : ℕ)
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hvA : ∀ i, v i ≤ A) :
    ∑ i ∈ Finset.range m, ENNReal.ofReal (a ^ i * (v i) ^ 2) ≤
      ENNReal.ofReal ((a - 1)⁻¹ * a ^ m * A ^ 2) := by
  have ha0 : 0 ≤ a := (zero_lt_one.trans ha).le
  calc
    _ ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (a ^ i * A ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv i) (hvA i) 2) (pow_nonneg ha0 _))
    _ = ENNReal.ofReal ((∑ i ∈ Finset.range m, a ^ i) * A ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg ha0 _) (sq_nonneg _)),
        Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [geom_sum_eq ha.ne', ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr ha.le)

private theorem frac_geometric_fine {a r B : ℝ} (ha : 0 ≤ a) (hb : a * r ^ 2 < 1)
    (m : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hvB : ∀ i, v i ≤ r ^ i * B) :
    (∑' i : ℕ, ENNReal.ofReal (a ^ (i + m) * (v (i + m)) ^ 2)) ≤
      ENNReal.ofReal ((1 - a * r ^ 2)⁻¹ * a ^ m * (r ^ m * B) ^ 2) := by
  let b := a * r ^ 2
  have hb0 : 0 ≤ b := mul_nonneg ha (sq_nonneg r)
  calc
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (b ^ i * (a ^ m * (r ^ m * B) ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv _) (hvB _) 2)
        (pow_nonneg ha _)).trans_eq ?_
      change _ = (a * r ^ 2) ^ i * _
      rw [pow_add a i m, pow_add r i m, mul_pow a, pow_right_comm r 2 i]
      ring
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (pow_nonneg hb0 _), ENNReal.ofReal_pow hb0]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hb0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hb),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hb.le))]
      congr 1
      ring

private theorem frac_join_geometric {P R Q A B : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ENNReal.ofReal (P * Q * A ^ 2) + ENNReal.ofReal (R * Q * B ^ 2) ≤
      ENNReal.ofReal ((P + R) * Q * (A + B) ^ 2) := by
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hP hQ) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hR hQ) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P * Q * (A + B) ^ 2 + R * Q * (A + B) ^ 2 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (le_add_of_nonneg_right hB) 2)
        (mul_nonneg hP hQ)) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB (le_add_of_nonneg_left hA) 2) (mul_nonneg hR hQ))
    _ = _ := by ring

private theorem frac_tsum_split (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' i : ℕ, f i) = (∑ i ∈ Finset.range m, f i) + ∑' i : ℕ, f (i + m) :=
  (ENNReal.summable (f := fun i ↦ f (i + m))).sum_add_tsum_nat_add'.symm

private theorem frac_split_series {a r A B : ℝ} (ha : 1 < a) (hr : 0 ≤ r)
    (hb : a * r ^ 2 < 1) (m : ℕ) (v : ℕ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ i, 0 ≤ v i) (hvA : ∀ i, v i ≤ A) (hvB : ∀ i, v i ≤ r ^ i * B) :
    (∑' i : ℕ, ENNReal.ofReal (a ^ i * (v i) ^ 2)) ≤
      ENNReal.ofReal (((a - 1)⁻¹ + (1 - a * r ^ 2)⁻¹) * a ^ m * (A + r ^ m * B) ^ 2) := by
  have ha0 : 0 ≤ a := (zero_lt_one.trans ha).le
  have hp : 0 < (a - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr ha)
  have hR : 0 < (1 - a * r ^ 2)⁻¹ := inv_pos.mpr (sub_pos.mpr hb)
  calc
    (∑' i : ℕ, ENNReal.ofReal (a ^ i * (v i) ^ 2)) =
        (∑ i ∈ Finset.range m, ENNReal.ofReal (a ^ i * (v i) ^ 2)) +
          ∑' i : ℕ, ENNReal.ofReal (a ^ (i + m) * (v (i + m)) ^ 2) :=
      frac_tsum_split _ m
    _ ≤ ENNReal.ofReal ((a - 1)⁻¹ * a ^ m * A ^ 2) +
        ENNReal.ofReal ((1 - a * r ^ 2)⁻¹ * a ^ m * (r ^ m * B) ^ 2) :=
      add_le_add (frac_geometric_coarse ha m v hv hvA) (frac_geometric_fine ha0 hb m v hv hvB)
    _ ≤ _ := frac_join_geometric hp.le hR.le (pow_nonneg ha0 m) hA
      (mul_nonneg (pow_nonneg hr m) hB)

private theorem frac_split_constants :
    1 < Real.sqrt 3 ∧ Real.sqrt 3 * (3 : ℝ)⁻¹ ^ 2 < 1 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · have h : Real.sqrt 3 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    nlinarith only [h]

private theorem frac_k_bound {d : ℕ} (G : ContinuousKCompetitor d)
    (F : UnitCubeEuclideanL2Field d) (hF : F.toField = G.toField) (t : ContinuousKScale) :
    continuousKFunctional t F ≤ t.1 * continuousKGradientNorm G := by
  refine (continuousKFunctional_le_competitor t F G).trans_eq ?_
  have hres : continuousKResidualNorm F G = 0 := by
    unfold continuousKResidualNorm BoundedMeasurableDomain.normalizedEuclideanLpNorm
      BoundedMeasurableDomain.normalizedLpNorm
      BoundedMeasurableDomain.normalizedLpFiniteENorm BoundedMeasurableDomain.normalizedLpENorm
    simp [hF]
  rw [continuousKFunctionalCompetitorValue, hres, zero_pow (by norm_num : 2 ≠ 0), zero_add, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (ContinuousKScale.pos t).le (continuousKGradientNorm_nonneg G))]

private theorem frac_k_bound_l2 {d : ℕ} (F : UnitCubeEuclideanL2Field d) (t : ContinuousKScale) :
    continuousKFunctional t F ≤
      ((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F).toReal := by
  let G : ContinuousKCompetitor d := default
  refine (continuousKFunctional_le_competitor t F G).trans_eq ?_
  have hgrad : continuousKGradientNorm G = 0 := by
    unfold continuousKGradientNorm BoundedMeasurableDomain.normalizedLpNorm
      BoundedMeasurableDomain.normalizedLpFiniteENorm BoundedMeasurableDomain.normalizedLpENorm
    have he : (fun x ↦ matrixFrobeniusMagnitude (G.gradient x)) = (fun _ : Vec d ↦ (0 : ℝ)) := by
      funext x
      rw [show G.gradient x = 0 by ext i j; rfl, matrixFrobeniusMagnitude_zero]
    simp [he]
  have hres : continuousKResidualNorm F G = ((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F).toReal := by
    unfold continuousKResidualNorm BoundedMeasurableDomain.normalizedEuclideanLpNorm
      BoundedMeasurableDomain.normalizedLpNorm BoundedMeasurableDomain.normalizedLpFiniteENorm
    have he : (fun x ↦ F x - G.toField x) = F.toField := by
      funext x
      rw [show G.toField x = 0 by ext i; rfl, sub_zero]
    change ((unitCenteredCubeDomain d).normalizedLpENorm 2
      (fun x ↦ euclideanNorm ((F.toField - G.toField) x))).toReal = _
    rw [show F.toField - G.toField = F.toField from he]
    rfl
  rw [continuousKFunctionalCompetitorValue, hgrad, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
    Real.sqrt_sq (continuousKResidualNorm_nonneg F G), hres]

/-- Fractional interpolation on the unit cube, at distance scale `3^{-m}`.
The energy is controlled by choosing the zero and exact `H¹` competitors in the K-functional. -/
theorem unitCube_fractional_interpolation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (G : ContinuousKCompetitor d) (F : UnitCubeEuclideanL2Field d),
      F.toField = G.toField →
      euclideanHsESeminorm ⟨1 / 4, by constructor <;> norm_num⟩ F ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 4) *
        (((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F).toReal +
          (3 : ℝ)⁻¹ ^ m * continuousKGradientNorm G)) := by
  let s : FractionalOrder := ⟨1 / 4, by constructor <;> norm_num⟩
  let E := allDimensionalHsToSampleConstant d
  have hE : E ≠ ∞ := (allDimensionalHsToSampleConstant_lt_top d).ne
  obtain ⟨ha, hb⟩ := frac_split_constants
  let D := (Real.sqrt 3 - 1)⁻¹ + (1 - Real.sqrt 3 * (3 : ℝ)⁻¹ ^ 2)⁻¹
  have hD : 0 < D := add_pos (inv_pos.mpr (sub_pos.mpr ha)) (inv_pos.mpr (sub_pos.mpr hb))
  let C := Real.sqrt ((E.toReal + 1) * D)
  have hC : 0 < C := Real.sqrt_pos.2 (mul_pos (by positivity) hD)
  refine ⟨C, hC, ?_⟩
  intro m G F hF
  let A := ((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F).toReal
  let B := continuousKGradientNorm G
  let v (i : ℕ) := continuousKFunctional (triadicContinuousKScale i) F
  have hbd := frac_split_series ha (by norm_num : (0 : ℝ) ≤ 3⁻¹) hb m v ENNReal.toReal_nonneg (continuousKGradientNorm_nonneg G)
    (fun i ↦ continuousKFunctional_nonneg _ _) (fun i ↦ frac_k_bound_l2 F _) (fun i ↦ frac_k_bound G F hF _)
  have hterm (i : ℕ) : triadicContinuousKSampleTerm s F i =
      ENNReal.ofReal ((Real.sqrt 3) ^ i * (v i) ^ 2) := by
    unfold triadicContinuousKSampleTerm
    have hp : 0 ≤ Real.rpow (triadicContinuousKScale i).1 (-2 * s.1) := Real.rpow_nonneg (triadicContinuousKScale_pos i).le _
    rw [← ENNReal.ofReal_mul hp]
    congr 2
    change ((3 : ℝ)⁻¹ ^ i) ^ (-2 * (1 / 4 : ℝ)) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (3 : ℝ)⁻¹),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have henergy : euclideanHsEnergy s F ≤ ENNReal.ofReal ((E.toReal + 1) *
      (D * (Real.sqrt 3) ^ m * (A + (3 : ℝ)⁻¹ ^ m * B) ^ 2)) := by
    have he := euclideanHsEnergy_le_mul_triadicContinuousKSampleEnergy_all_dim s F
    unfold triadicContinuousKSampleEnergy at he
    simp_rw [hterm] at he
    have hEC : E ≤ ENNReal.ofReal (E.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal hE]
      exact ENNReal.ofReal_le_ofReal (by simp)
    refine he.trans ((mul_le_mul' hEC hbd).trans_eq ?_)
    exact (ENNReal.ofReal_mul (by positivity : 0 ≤ E.toReal + 1)).symm
  have heq : (E.toReal + 1) * (D * (Real.sqrt 3) ^ m * (A + (3 : ℝ)⁻¹ ^ m * B) ^ 2) =
      (C * (3 : ℝ) ^ ((m : ℝ) / 4) * (A + (3 : ℝ)⁻¹ ^ m * B)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (E.toReal + 1) * D),
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    have he : (1 / 2 : ℝ) * m = (m / 4 : ℝ) * (2 : ℕ) := by norm_num; ring
    rw [he]
    ring
  change euclideanHsEnergy s F ^ ((2 : ℝ)⁻¹) ≤ _
  rw [heq] at henergy
  refine (ENNReal.rpow_le_rpow henergy (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (continuousKGradientNorm_nonneg G))))]

end AZCondensed.Prelim
