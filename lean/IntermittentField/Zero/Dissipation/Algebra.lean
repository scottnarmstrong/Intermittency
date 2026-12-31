module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Model.Core.Rotation

/-! # Algebra of the equipartition transfer at `ν = 0` (09:6)

A pointwise inequality comparing the dissipation error of a cell at viscosity `0` with the one at
viscosity `ν` (`zdiss_pointwise`), its average over a finite set of cells (`zdiss_cellAvg_le`), the
quadratic form against the operator norm (`zdiss_abs_vecDot_sub_le`), and the `L²` bound of an
`L²`-small error (`zdiss_integral_sq_le`).
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The quadratic form of a difference is bounded by the operator norm, for a unit vector. -/
theorem zdiss_abs_vecDot_sub_le (A B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    |vecDot e (matVecMul A e) - vecDot e (matVecMul B e)| ≤ matrixOperatorNorm (A - B) := by
  have h1 : vecDot e (matVecMul A e) - vecDot e (matVecMul B e) = vecDot e (matVecMul (A - B) e) := by
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have h2 := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (A - B) e
  rw [← vecNorm_sq_eq_vecNormSq, he, one_pow, mul_one] at h2
  rwa [h1]

/-- The norm of `A e` for a unit vector `e` is `1`-Lipschitz in the operator norm of `A`. -/
theorem zdiss_abs_vecNorm_sub_le (A B : Mat d) {e : Vec d} (he : vecNorm e = 1) :
    |vecNorm (matVecMul A e) - vecNorm (matVecMul B e)| ≤ matrixOperatorNorm (A - B) := by
  have h1 : matVecMul A e - matVecMul B e = matVecMul (A - B) e := by
    ext i
    simp only [matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (A - B) e
  rw [he, mul_one] at h2
  refine (abs_norm_sub_norm_le (WithLp.toLp 2 (matVecMul A e)) (WithLp.toLp 2 (matVecMul B e))).trans ?_
  refine le_trans (le_of_eq ?_) h2
  rw [← h1]
  rfl

/-- **The cell error at `ν = 0`** (09:6): if the energy `Y₀` and the cell-matrix norm `b₀` are within
`δ` of `Yν` and `bν`, then `|Y₀ - c b₀²| ≤ (1 + 1/N) |Yν - c bν²| + Yν/N + δ + c (N+1) δ²`. -/
theorem zdiss_pointwise {Y0 Yν b0 bν δ c : ℝ} {N : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hb0 : 0 ≤ b0)
    (hbν : 0 ≤ bν) (hY : |Yν - Y0| ≤ δ) (hb : |bν - b0| ≤ δ) :
    |Y0 - c * b0 ^ 2| ≤ (1 + 1 / N) * |Yν - c * bν ^ 2| + 1 / N * Yν + (δ + c * (N + 1) * δ ^ 2) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hY
  have h1 : |bν ^ 2 - b0 ^ 2| ≤ bν ^ 2 / N + (N + 1) * δ ^ 2 := by
    have hb' := abs_le.1 hb
    have h2 : b0 ≤ bν + δ := by linarith
    have h3 : |bν ^ 2 - b0 ^ 2| = |bν - b0| * (bν + b0) := by
      rw [← abs_of_nonneg (add_nonneg hbν hb0), ← abs_mul]; congr 1; ring
    rw [h3]
    have h4 : |bν - b0| * (bν + b0) ≤ δ * (2 * bν + δ) :=
      mul_le_mul hb (by linarith) (add_nonneg hbν hb0) hδ
    have h5 : 2 * bν * δ ≤ bν ^ 2 / N + N * δ ^ 2 := by
      have : 0 ≤ (bν - N * δ) ^ 2 := sq_nonneg _
      rw [div_add' _ _ _ hN.ne', le_div_iff₀ hN]
      nlinarith
    nlinarith
  have h6 : c * bν ^ 2 ≤ Yν + |Yν - c * bν ^ 2| := by linarith [neg_abs_le (Yν - c * bν ^ 2)]
  have h7 : c * (bν ^ 2 / N) ≤ (Yν + |Yν - c * bν ^ 2|) / N := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h6 hN.le
  have h8 : |bν ^ 2 - b0 ^ 2| * c ≤ (bν ^ 2 / N + (N + 1) * δ ^ 2) * c := mul_le_mul_of_nonneg_right h1 hc
  calc |Y0 - c * b0 ^ 2| = |(Y0 - Yν) + (Yν - c * bν ^ 2) + c * (bν ^ 2 - b0 ^ 2)| := by
        congr 1; ring
    _ ≤ |Y0 - Yν| + |Yν - c * bν ^ 2| + |c * (bν ^ 2 - b0 ^ 2)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ δ + |Yν - c * bν ^ 2| + c * (bν ^ 2 / N + (N + 1) * δ ^ 2) := by
        rw [abs_mul, abs_of_nonneg hc, abs_sub_comm]
        have := mul_le_mul_of_nonneg_left h1 hc
        linarith
    _ ≤ _ := by
        have : c * (bν ^ 2 / N + (N + 1) * δ ^ 2) =
            c * (bν ^ 2 / N) + c * (N + 1) * δ ^ 2 := by ring
        rw [this]
        have e1 : (Yν + |Yν - c * bν ^ 2|) / N = Yν / N + |Yν - c * bν ^ 2| / N := add_div _ _ _
        have e2 : (1 + 1 / N) * |Yν - c * bν ^ 2| = |Yν - c * bν ^ 2| + |Yν - c * bν ^ 2| / N := by
          ring
        have e3 : 1 / N * Yν = Yν / N := one_div_mul_eq_div _ _
        linarith [h7, h8]

/-- An average over a finite set of cells of terms bounded by `α V + β Y + γ`. -/
theorem zdiss_cellAvg_le {S : Set (Fin d → ℤ)} (hS : S.Finite) {P V Y : S → ℝ} {α β γ : ℝ}
    (h : ∀ y, P y ≤ α * V y + β * Y y + γ) (hγ : 0 ≤ γ) :
    cellAvg S P ≤ α * cellAvg S V + β * cellAvg S Y + γ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | hpos
  · rw [Nat.card_coe_set_eq] at h0
    simp [cellAvg, h0, hγ]
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  have hc : (0 : ℝ) < Nat.card S := by exact_mod_cast hpos
  rw [Nat.card_eq_fintype_card] at hc ⊢
  rw [div_le_iff₀ hc]
  have := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset S)) ↦ h y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have e : (α * ((∑ y, V y) / Fintype.card S) + β * ((∑ y, Y y) / Fintype.card S) + γ) *
      Fintype.card S = α * ∑ y, V y + β * ∑ y, Y y + Fintype.card S * γ := by
    field_simp
  rw [e]
  linarith

end IntermittentField
