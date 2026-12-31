module

public import Homogenization.Ambient.CoefficientField
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Factoring the pairing of the two affine expansions -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory ProbabilityTheory

/-- Expand the pairing in the two finite slope vectors. -/
theorem omission_affine_dot_expand {d : ℕ} (p q : Vec d) (u v : Fin d → Vec d) :
    vecDot (∑ i, p i • u i) (∑ j, q j • v j) =
      ∑ i, ∑ j, (p i * q j) * vecDot (u i) (v j) := by
  unfold vecDot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ k, ∑ i, ∑ j, (p i * u i k) * (q j * v j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ k, (p i * u i k) * (q j * v j k) := by
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- The order of the forward and adjoint basis fields in the main term
is the order in sections/05-contraction.tex:242–246. Independence of the
two shell bands factors each entry, and the scalar mixed pairing leaves
the dot product of the two upper-shell slopes. -/
theorem omission_affine_pairing_factorization {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q : Ω → Vec d) (u v : Ω → Fin d → Vec d)
    (a : ℝ)
    (hpq : ∀ i j, Integrable (fun ω => p ω i * q ω j) μ)
    (huv : ∀ i j, Integrable (fun ω => vecDot (u ω i) (v ω j)) μ)
    (hindep : ∀ i j, IndepFun (fun ω => p ω i * q ω j) (fun ω => vecDot (u ω i) (v ω j)) μ)
    (hscalar : ∀ i j, (∫ ω, vecDot (u ω i) (v ω j) ∂μ) = if i = j then a else 0) :
    (∫ ω, vecDot (∑ i, p ω i • u ω i) (∑ j, q ω j • v ω j) ∂μ) =
      a * ∫ ω, vecDot (p ω) (q ω) ∂μ := by
  classical
  have hprod (i j : Fin d) : Integrable (fun ω => (p ω i * q ω j) * vecDot (u ω i) (v ω j)) μ :=
    (hindep i j).integrable_mul (hpq i j) (huv i j)
  calc
    _ = ∑ i, ∑ j, ∫ ω, (p ω i * q ω j) * vecDot (u ω i) (v ω j) ∂μ := by
      simp_rw [omission_affine_dot_expand]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hprod i j)]
      congr 1
      funext i
      exact integral_finsetSum _ fun j _ => hprod i j
    _ = ∑ i, (∫ ω, p ω i * q ω i ∂μ) * a := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [(hindep i _).integral_fun_mul_eq_mul_integral
        (hpq i _).aestronglyMeasurable (huv i _).aestronglyMeasurable, hscalar]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [← Finset.sum_mul, mul_comm]
      unfold vecDot
      rw [integral_finsetSum _ (fun i _ => hpq i i)]

end SpontaneousStochasticity.Omit
