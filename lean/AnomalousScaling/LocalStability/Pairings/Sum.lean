module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.LocalStability.Pairings.Localize

/-!
# Summation of the Whitney terms

AZ `sections/12-local-stability.tex:286-296`, Steps 2 and 3 of Lemma `l.loc.pairings`: the
Cauchy--Schwarz inequality over the Whitney cubes, once each of the two pairings is bounded cube by
cube. Here `v Q = |Q|`, `Γ`, `Γψ` are the energy sizes of the adjoint solutions, `Yw`, `Yu` the
oscillation-plus-forcing sizes of `w` and `u`, and `τ` is the size of the band forcing.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.LocalStability

theorem pairings_sum_le {ι : Type*} {v Γ Γψ Yw Yu : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hΓ : ∀ i, 0 ≤ Γ i) (hΓψ : ∀ i, 0 ≤ Γψ i) (hYw : ∀ i, 0 ≤ Yw i) (hYu : ∀ i, 0 ≤ Yu i)
    {K C σ V τ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hσ : 0 < σ) (hV : 0 < V) (hτ : 0 ≤ τ)
    {I₁ I₂ Sw Su : ℝ≥0∞}
    (h₁ : I₁ ≤ ∑' i, ENNReal.ofReal (K * Real.sqrt σ) * ENNReal.ofReal (v i * Γ i * Yw i))
    (h₂ : I₂ ≤ ∑' i, ENNReal.ofReal (K * Real.sqrt σ) *
      ENNReal.ofReal (v i * (Γψ i + τ * Γ i) * Yu i))
    (hT : ∑' i, ENNReal.ofReal (v i * Γ i ^ 2) ≤ ENNReal.ofReal (C * (σ * V)⁻¹))
    (hw : ∑' i, ENNReal.ofReal (v i * Yw i ^ 2) ≤ ENNReal.ofReal (2 * V) * Sw)
    (hu : ∑' i, ENNReal.ofReal (v i * Yu i ^ 2) ≤ ENNReal.ofReal (2 * V) * Su) :
    I₁ ≤ ENNReal.ofReal (K * Real.sqrt (2 * C)) * Sw ^ (1 / 2 : ℝ) ∧
      I₂ ≤ ENNReal.ofReal (K * (Real.sqrt 2 + Real.sqrt (2 * C))) *
        (ENNReal.ofReal (Real.sqrt (σ * V)) *
            (∑' i, ENNReal.ofReal (v i * Γψ i ^ 2)) ^ (1 / 2 : ℝ) + ENNReal.ofReal τ) *
          Su ^ (1 / 2 : ℝ) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hroot : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) :=
    fun x hx ↦ by rw [ENNReal.ofReal_rpow_of_nonneg hx hhalf, Real.sqrt_eq_rpow]
  have hσV : 0 < σ * V := mul_pos hσ hV
  have hCS : ∀ (a Y : ι → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ Y i) → ∀ S : ℝ≥0∞,
      ∑' i, ENNReal.ofReal (v i * Y i ^ 2) ≤ ENNReal.ofReal (2 * V) * S →
      ∑' i, ENNReal.ofReal (v i * a i * Y i) ≤
        (∑' i, ENNReal.ofReal (v i * a i ^ 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (Real.sqrt (2 * V)) * S ^ (1 / 2 : ℝ)) := by
    intro a Y ha hY S hS
    refine (pairings_tsum_le_sqrt_mul_sqrt hv ha hY).trans (mul_le_mul_right ?_ _)
    refine (ENNReal.rpow_le_rpow hS hhalf).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, hroot _ (by positivity)]
  have hsplit : Real.sqrt σ * Real.sqrt (C * (σ * V)⁻¹) * Real.sqrt (2 * V) =
      Real.sqrt (2 * C) := by
    rw [← Real.sqrt_mul hσ.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hsplit' : Real.sqrt σ * Real.sqrt (2 * V) = Real.sqrt 2 * Real.sqrt (σ * V) := by
    rw [← Real.sqrt_mul hσ.le, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hTle : (∑' i, ENNReal.ofReal (v i * Γ i ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (C * (σ * V)⁻¹)) :=
    (ENNReal.rpow_le_rpow hT hhalf).trans_eq (hroot _ (mul_nonneg hC (inv_nonneg.2 hσV.le)))
  have hKσ : 0 ≤ K * Real.sqrt σ := mul_nonneg hK (Real.sqrt_nonneg _)
  have e2 : ENNReal.ofReal (K * Real.sqrt σ) * ENNReal.ofReal (Real.sqrt (C * (σ * V)⁻¹)) *
        ENNReal.ofReal (Real.sqrt (2 * V)) =
      ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (2 * C)) := by
    rw [← ENNReal.ofReal_mul hKσ, ← ENNReal.ofReal_mul (mul_nonneg hKσ (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul hK, ← hsplit]
    congr 1
    ring
  constructor
  · refine h₁.trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right ((hCS Γ Yw hΓ hYw Sw hw).trans (mul_le_mul_left hTle _)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hK (q := Real.sqrt (2 * C)), ← e2]
    ring
  · have hadd : ∑' i, ENNReal.ofReal (v i * (Γψ i + τ * Γ i) * Yu i) =
        (∑' i, ENNReal.ofReal (v i * Γψ i * Yu i)) +
          ENNReal.ofReal τ * ∑' i, ENNReal.ofReal (v i * Γ i * Yu i) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun i ↦ ?_
      rw [← ENNReal.ofReal_mul hτ, ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (hv i) (hΓψ i)) (hYu i))
        (mul_nonneg hτ (mul_nonneg (mul_nonneg (hv i) (hΓ i)) (hYu i)))]
      congr 1
      ring
    refine h₂.trans ?_
    rw [ENNReal.tsum_mul_left, hadd]
    refine (mul_le_mul_right (add_le_add (hCS Γψ Yu hΓψ hYu Su hu)
      (mul_le_mul_right ((hCS Γ Yu hΓ hYu Su hu).trans (mul_le_mul_left hTle _)) _)) _).trans ?_
    set P := (∑' i, ENNReal.ofReal (v i * Γψ i ^ 2)) ^ (1 / 2 : ℝ) with hP
    set R := Su ^ (1 / 2 : ℝ) with hR
    have e1 : ENNReal.ofReal (K * Real.sqrt σ) * ENNReal.ofReal (Real.sqrt (2 * V)) =
        ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (Real.sqrt (σ * V)) := by
      rw [← ENNReal.ofReal_mul hKσ, ← ENNReal.ofReal_mul hK,
        ← ENNReal.ofReal_mul (mul_nonneg hK (Real.sqrt_nonneg _)), mul_assoc, hsplit',
        ← mul_assoc]
    have hexp : ENNReal.ofReal (K * Real.sqrt σ) *
          (P * (ENNReal.ofReal (Real.sqrt (2 * V)) * R) +
            ENNReal.ofReal τ * (ENNReal.ofReal (Real.sqrt (C * (σ * V)⁻¹)) *
              (ENNReal.ofReal (Real.sqrt (2 * V)) * R))) =
        (ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt 2)) *
            (ENNReal.ofReal (Real.sqrt (σ * V)) * P) * R +
          (ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (2 * C))) * ENNReal.ofReal τ * R := by
      rw [← mul_assoc (ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt 2)), ← e1, ← e2]
      ring
    have hA : ENNReal.ofReal (K * (Real.sqrt 2 + Real.sqrt (2 * C))) =
        ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt 2) +
          ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt (2 * C)) := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        mul_add]
    rw [hexp, hA]
    rw [← add_mul]
    refine mul_le_mul_left ?_ _
    rw [add_mul, mul_add, mul_add]
    exact add_le_add le_self_add le_add_self

end AnomalousScaling.LocalStability
