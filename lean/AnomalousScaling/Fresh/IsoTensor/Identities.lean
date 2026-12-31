module

public import Homogenization.Ambient.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# The tensor `C` and the matrix `V(ζ)` of AZ, Definition 3.5(c) (`d.fresh`)

The identities printed after the two definitions: `V(ζ)` is the contraction of `C` with `ζ ⊗ ζ`,
`tr V(ζ) = |ζ|²` and `ζ · V(ζ)ζ = |ζ|⁴ / (d + 2)`, together with the contraction of `C` over its
first and third indices, which fixes the factor of an isotropic covariance (AZ, Lemma 6.2).

The tensor and the matrix are explicit variables; the hypotheses `hC` and `hV` are their defining
equations.
-/

public section

namespace AnomalousScaling.Fresh

open Homogenization Matrix

variable {d : ℕ} {C : Fin d → Fin d → Fin d → Fin d → ℝ}

/-- `V(ζ)_{i₂i₄} = ∑_{i₁,i₃} ζ_{i₁} ζ_{i₃} C_{i₁i₂i₃i₄}`. -/
theorem freshV_eq_sum_freshC
    (hC : ∀ i₁ i₂ i₃ i₄, C i₁ i₂ i₃ i₄ =
      (((d : ℝ) + 1) * (1 : Mat d) i₁ i₃ * (1 : Mat d) i₂ i₄
          - (1 : Mat d) i₁ i₂ * (1 : Mat d) i₃ i₄ - (1 : Mat d) i₁ i₄ * (1 : Mat d) i₂ i₃) /
        (((d : ℝ) - 1) * ((d : ℝ) + 2)))
    {ζ : Vec d} {V : Mat d}
    (hV : ∀ i j, V i j = (((d : ℝ) + 1) * vecNormSq ζ * (1 : Mat d) i j - 2 * (ζ i * ζ j)) /
      (((d : ℝ) - 1) * ((d : ℝ) + 2)))
    (i₂ i₄ : Fin d) : V i₂ i₄ = ∑ i₁, ∑ i₃, ζ i₁ * ζ i₃ * C i₁ i₂ i₃ i₄ := by
  have hsum : ∑ i₁, ∑ i₃, ζ i₁ * ζ i₃ * (((d : ℝ) + 1) * (1 : Mat d) i₁ i₃ * (1 : Mat d) i₂ i₄
        - (1 : Mat d) i₁ i₂ * (1 : Mat d) i₃ i₄ - (1 : Mat d) i₁ i₄ * (1 : Mat d) i₂ i₃) =
      ((d : ℝ) + 1) * vecNormSq ζ * (1 : Mat d) i₂ i₄ - 2 * (ζ i₂ * ζ i₄) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp [Matrix.one_apply, vecNormSq, vecDot, mul_ite, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mul_sum]
    split_ifs
    · rw [two_mul, sub_sub]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    · ring
  rw [hV, ← hsum]
  simp only [hC, mul_div_assoc', Finset.sum_div]

/-- `tr V(ζ) = |ζ|²`. -/
theorem trace_freshV (hd : 2 ≤ d) {ζ : Vec d} {V : Mat d}
    (hV : ∀ i j, V i j = (((d : ℝ) + 1) * vecNormSq ζ * (1 : Mat d) i j - 2 * (ζ i * ζ j)) /
      (((d : ℝ) - 1) * ((d : ℝ) + 2))) :
    V.trace = vecNormSq ζ := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hζ : ∑ i, ζ i * ζ i = vecNormSq ζ := rfl
  simp only [Matrix.trace, Matrix.diag, hV, Matrix.one_apply_eq, mul_one, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hζ]
  field_simp
  ring

/-- `ζ · V(ζ)ζ = |ζ|⁴ / (d + 2)`. -/
theorem vecDot_matVecMul_freshV (hd : 2 ≤ d) {ζ : Vec d} {V : Mat d}
    (hV : ∀ i j, V i j = (((d : ℝ) + 1) * vecNormSq ζ * (1 : Mat d) i j - 2 * (ζ i * ζ j)) /
      (((d : ℝ) - 1) * ((d : ℝ) + 2))) :
    vecDot ζ (matVecMul V ζ) = vecNormSq ζ ^ 2 / ((d : ℝ) + 2) := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  set a : ℝ := ((d : ℝ) + 1) * vecNormSq ζ with ha
  set D : ℝ := ((d : ℝ) - 1) * ((d : ℝ) + 2) with hD
  have hrow : ∀ i, matVecMul V ζ i = (a - 2 * vecNormSq ζ) / D * ζ i := by
    intro i
    have : ∀ j, V i j * ζ j = (a * ((1 : Mat d) i j * ζ j) - 2 * ζ i * (ζ j * ζ j)) / D := by
      intro j
      rw [hV]
      ring
    have hone : ∑ j, (1 : Mat d) i j * ζ j = ζ i := by
      simp [Matrix.one_apply]
    have hζ : ∑ j, ζ j * ζ j = vecNormSq ζ := rfl
    simp only [matVecMul, this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hone,
      hζ]
    ring
  have hζ : ∑ i, ζ i * ζ i = vecNormSq ζ := rfl
  simp only [vecDot, hrow, mul_left_comm (ζ _), ← Finset.mul_sum, hζ]
  rw [ha, hD]
  field_simp
  ring

/-- `∑_i C_{ijik} = δ_{jk}`. -/
theorem sum_freshC_contract (hd : 2 ≤ d)
    (hC : ∀ i₁ i₂ i₃ i₄, C i₁ i₂ i₃ i₄ =
      (((d : ℝ) + 1) * (1 : Mat d) i₁ i₃ * (1 : Mat d) i₂ i₄
          - (1 : Mat d) i₁ i₂ * (1 : Mat d) i₃ i₄ - (1 : Mat d) i₁ i₄ * (1 : Mat d) i₂ i₃) /
        (((d : ℝ) - 1) * ((d : ℝ) + 2)))
    (j k : Fin d) : ∑ i, C i j i k = (1 : Mat d) j k := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hdelta : ∑ i, (1 : Mat d) i j * (1 : Mat d) i k = (1 : Mat d) j k := by
    simp [Matrix.one_apply, eq_comm]
  have hdelta' : ∑ i, (1 : Mat d) i k * (1 : Mat d) j i = (1 : Mat d) j k := by
    simp [Matrix.one_apply, eq_comm]
  simp only [hC, ← Finset.sum_div, Finset.sum_sub_distrib, hdelta, hdelta', Matrix.one_apply_eq,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end AnomalousScaling.Fresh
