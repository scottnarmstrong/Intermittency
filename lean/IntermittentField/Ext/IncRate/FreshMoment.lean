module

public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.MeasureTheory.Function.L2Space
import AnomalousScaling.Fresh.IsoTensor.Identities
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Projected second moment of a fresh block

The covariance calculation in the main term of Proposition 11.8
(*The intermittent field*, 08-exponents.tex:410–414).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped BigOperators

namespace IntermittentField

variable {d : ℕ}

private theorem incrate_freshC_projection (z e : Vec d) :
    (∑ a : Fin d × Fin d, ∑ b : Fin d × Fin d,
      (z a.1 * e a.2) * (z b.1 * e b.2) * AnomalousScaling.freshC d a.1 a.2 b.1 b.2) =
    (((d : ℝ) + 1) * vecNormSq z * vecNormSq e - 2 * vecDot z e ^ 2) /
      (((d : ℝ) - 1) * ((d : ℝ) + 2)) := by
  let V : Mat d := fun j l ↦
    (((d : ℝ) + 1) * vecNormSq z * (1 : Mat d) j l - 2 * (z j * z l)) /
      (((d : ℝ) - 1) * ((d : ℝ) + 2))
  have hV (j l : Fin d) : V j l =
      ∑ i, ∑ k, z i * z k * AnomalousScaling.freshC d i j k l :=
    AnomalousScaling.Fresh.freshV_eq_sum_freshC
      (fun _ _ _ _ ↦ rfl) (V := V) (fun _ _ ↦ rfl) j l
  calc
    _ = ∑ j, ∑ l, (e j * e l) * V j l := by
      simp only [Fintype.sum_prod_type, hV, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j : Fin d ↦ ∑ k, ∑ l,
        z i * e j * (z k * e l) * AnomalousScaling.freshC d i j k l)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        _ = ∑ i, ∑ l, ∑ k, z i * e j * (z k * e l) *
            AnomalousScaling.freshC d i j k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by
      dsimp only [V]
      simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
      congr 1
      congr 1
      · change (∑ j, ∑ l, e j * e l * (((d : ℝ) + 1) * vecNormSq z * (1 : Mat d) j l)) =
          ((d : ℝ) + 1) * vecNormSq z * vecNormSq e
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        unfold vecNormSq vecDot
        rw [← Finset.sum_mul]
        exact mul_comm _ _
      · unfold vecDot
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Covariance control of a centered matrix gives the lower bound for its
quadratic projection in the fresh part of a block. -/
theorem incrate_fresh_projected_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 2 ≤ d) {T : Ω → Mat d} {τ δ : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) (hδ : 0 ≤ δ)
    (hT : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ)
    (hmean : ∀ i j, ∫ ω, T ω i j ∂μ = 0)
    (hcov : ∀ i j k l, |(∫ ω, T ω i j * T ω k l ∂μ) -
      τ * AnomalousScaling.freshC d i j k l| ≤ δ)
    (z e : Vec d) (he : vecNorm e = 1) :
    let F := fun ω ↦ vecDot z (matVecMul (1 + T ω) e)
    Integrable (fun ω ↦ F ω ^ 2) μ ∧
      (τ / ((d : ℝ) + 2) - (d : ℝ) ^ 2 * δ) * vecNormSq z ≤ ∫ ω, F ω ^ 2 ∂μ := by
  classical
  dsimp only
  let w (a : Fin d × Fin d) : ℝ := z a.1 * e a.2
  let X (a : Fin d × Fin d) (ω : Ω) : ℝ := w a * T ω a.1 a.2
  let S (ω : Ω) : ℝ := ∑ a, X a ω
  have hX (a : Fin d × Fin d) : MemLp (X a) 2 μ := (hT a.1 a.2).const_mul (w a)
  have hS : MemLp S 2 μ := memLp_finsetSum _ fun a _ ↦ hX a
  have hSm : ∫ ω, S ω ∂μ = 0 := by
    unfold S
    rw [integral_finsetSum _ (fun a _ ↦ (hX a).integrable (by norm_num))]
    simp only [X, integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hF (ω : Ω) : vecDot z (matVecMul (1 + T ω) e) = vecDot z e + S ω := by
    simp only [S, X, w, vecDot, matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      mul_add, Fintype.sum_prod_type, Finset.mul_sum]
    congr 1
    · simp [Matrix.one_apply, ite_mul]
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS₂ : Integrable (fun ω ↦ S ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).1 hS
  have hF₂ : Integrable (fun ω ↦ vecDot z (matVecMul (1 + T ω) e) ^ 2) μ := by
    simp only [hF]
    have hm := (memLp_const (vecDot z e)).add hS
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  refine ⟨hF₂, ?_⟩
  have hsum : (∫ ω, S ω ^ 2 ∂μ) =
      ∑ a : Fin d × Fin d, ∑ b : Fin d × Fin d, w a * w b *
        (∫ ω, T ω a.1 a.2 * T ω b.1 b.2 ∂μ) := by
    calc
      _ = ∫ ω, ∑ a, ∑ b, X a ω * X b ω ∂μ := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ a, ∫ ω, ∑ b, X a ω * X b ω ∂μ :=
        integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hX a).integrable_mul (hX b))
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ (fun b _ ↦ show Integrable (fun ω ↦ X a ω * X b ω) μ
          from (hX a).integrable_mul (hX b))]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [X]; ring)
  have hdiff (a b : Fin d × Fin d) :
      τ * (w a * w b * AnomalousScaling.freshC d a.1 a.2 b.1 b.2) -
          (δ * |w a| * |w b|) ≤
        w a * w b * (∫ ω, T ω a.1 a.2 * T ω b.1 b.2 ∂μ) := by
    have hcov' : |τ * AnomalousScaling.freshC d a.1 a.2 b.1 b.2 -
        ∫ ω, T ω a.1 a.2 * T ω b.1 b.2 ∂μ| ≤ δ :=
      by rw [abs_sub_comm]; exact hcov a.1 a.2 b.1 b.2
    have H := mul_le_mul_of_nonneg_right hcov' (abs_nonneg (w a * w b))
    rw [← abs_mul, abs_mul (w a), ← mul_assoc δ] at H
    have h := (le_abs_self ((τ * AnomalousScaling.freshC d a.1 a.2 b.1 b.2 -
        ∫ ω, T ω a.1 a.2 * T ω b.1 b.2 ∂μ) * (w a * w b))).trans H
    linarith only [h]
  have hw : (∑ a : Fin d × Fin d, |w a|) ^ 2 ≤ (d : ℝ) ^ 2 * vecNormSq z := by
    have he₂ : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (s := Finset.univ)
      (f := fun _ : Fin d × Fin d ↦ (1 : ℝ)) (g := fun a ↦ |w a|)
    have hw₂ : (∑ a : Fin d × Fin d, |w a| ^ 2) = vecNormSq z * vecNormSq e := by
      simp only [sq_abs, w, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [vecNormSq, vecDot, sq]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_fin, ← pow_two] at hh
    simpa only [← sq_abs (w _), hw₂, he₂, mul_one, Nat.cast_pow] using hh
  have hint : (∫ ω, vecDot z (matVecMul (1 + T ω) e) ^ 2 ∂μ) =
      vecDot z e ^ 2 + ∫ ω, S ω ^ 2 ∂μ := by
    have hlin := (hS.integrable (by norm_num)).const_mul (2 * vecDot z e)
    calc
      _ = ∫ ω, (vecDot z e ^ 2 + (2 * vecDot z e * S ω)) + S ω ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun ω ↦ by rw [hF]; ring)
      _ = _ := by
        rw [integral_add (f := fun ω ↦ vecDot z e ^ 2 + 2 * vecDot z e * S ω)
          ((integrable_const _).add hlin) hS₂,
          integral_add (f := fun _ ↦ vecDot z e ^ 2) (integrable_const _) hlin,
          integral_const_mul, hSm]
        simp
  have hc := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ hdiff a b
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hc
  rw [mul_assoc δ, ← sq, show w = (fun a ↦ z a.1 * e a.2) by rfl,
    incrate_freshC_projection, ← hsum] at hc
  have he₂ : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
  rw [he₂, mul_one] at hc
  have hD : 0 < ((d : ℝ) - 1) * ((d : ℝ) + 2) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (by linarith) (by positivity)
  have hcoeff : 0 ≤ 1 - 2 * τ / (((d : ℝ) - 1) * ((d : ℝ) + 2)) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    apply sub_nonneg.mpr
    rw [div_le_one hD]
    nlinarith [hτ.2]
  have hz : 0 ≤ vecNormSq z := by rw [← vecNorm_sq_eq_vecNormSq]; positivity
  have hh := mul_le_mul_of_nonneg_left hw hδ
  have hz₀ := mul_nonneg hcoeff (sq_nonneg (vecDot z e))
  rw [hint]
  calc
    _ ≤ vecDot z e ^ 2 +
        (τ * (((d : ℝ) + 1) * vecNormSq z - 2 * vecDot z e ^ 2) /
          (((d : ℝ) - 1) * ((d : ℝ) + 2)) - δ * (d : ℝ) ^ 2 * vecNormSq z) := by
      have hgap : 0 ≤
          τ * (2 * vecNormSq z) / (((d : ℝ) - 1) * ((d : ℝ) + 2)) :=
        div_nonneg (mul_nonneg hτ.1 (mul_nonneg (by norm_num) hz)) hD.le
      linarith only [hz₀, hgap, show
          vecDot z e ^ 2 +
            (τ * (((d : ℝ) + 1) * vecNormSq z - 2 * vecDot z e ^ 2) /
              (((d : ℝ) - 1) * ((d : ℝ) + 2)) - δ * (d : ℝ) ^ 2 * vecNormSq z) =
          (τ / ((d : ℝ) + 2) - (d : ℝ) ^ 2 * δ) * vecNormSq z +
            (1 - 2 * τ / (((d : ℝ) - 1) * ((d : ℝ) + 2))) * vecDot z e ^ 2 +
            τ * (2 * vecNormSq z) / (((d : ℝ) - 1) * ((d : ℝ) + 2)) by
        have h₁ : (d : ℝ) - 1 ≠ 0 := left_ne_zero_of_mul hD.ne'
        have h₂ : (d : ℝ) + 2 ≠ 0 := right_ne_zero_of_mul hD.ne'
        field_simp
        ring]
    _ ≤ _ := by
      rw [mul_div_assoc]
      have h := sub_le_sub_left hh
        (τ * ((((d : ℝ) + 1) * vecNormSq z - 2 * vecDot z e ^ 2) /
          (((d : ℝ) - 1) * ((d : ℝ) + 2))))
      have h' := h.trans hc
      simpa only [mul_assoc] using add_le_add_right h' (vecDot z e ^ 2)

end IntermittentField
