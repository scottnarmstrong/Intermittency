module

public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.freshV
public import AnomalousScaling.Frozen.Defs.growthExponent
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import AnomalousScaling.Fresh.IsoTensor.Identities

/-!
# Covariance contractions for the fresh-field moment

An entrywise covariance error controls the two quadratic terms of the
perturbed-vector expansion. The trace and quadratic form of the reference
matrix are the identities of Definition 3.5(c).
-/

public section

open MeasureTheory Homogenization Book.Ch02

namespace AnomalousScaling.Fresh

/-- The expected product of two finite linear combinations of (L^2) variables. -/
theorem integral_linear_mul_linear {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X Y : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hY : ∀ i, MemLp (Y i) 2 μ) (a : ι → ℝ) :
    (∫ ω, (∑ i, a i * X i ω) * (∑ j, a j * Y j ω) ∂μ) =
      ∑ i, ∑ j, a i * a j * ∫ ω, X i ω * Y j ω ∂μ := by
  have hint (i j : ι) : Integrable (fun ω ↦ (a i * a j) * (X i ω * Y j ω)) μ :=
    ((hX i).integrable_mul (hY j)).const_mul _
  have he (ω : Ω) : (∑ i, a i * X i ω) * (∑ j, a j * Y j ω) =
      ∑ i, ∑ j, (a i * a j) * (X i ω * Y j ω) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private theorem abs_unit_entry_le {d : ℕ} {ζ : Vec d} (hζ : vecNorm ζ = 1) (i : Fin d) :
    |ζ i| ≤ 1 := by
  rw [← hζ, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 ζ) i

private theorem abs_weighted_sum_sub_le {d : ℕ} {ζ : Vec d} (hζ : vecNorm ζ = 1)
    {A B : Fin d → Fin d → ℝ} {e : ℝ}
    (h : ∀ i j, |A i j - B i j| ≤ e) :
    |(∑ i, ∑ j, ζ i * ζ j * A i j) - ∑ i, ∑ j, ζ i * ζ j * B i j| ≤ (d : ℝ) ^ 2 * e := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |ζ i * ζ j * (A i j - B i j)| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, e := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      have hunit := mul_le_mul (abs_unit_entry_le hζ i) (abs_unit_entry_le hζ j)
        (abs_nonneg _) zero_le_one
      rw [mul_one] at hunit
      exact (mul_le_mul hunit (h i j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The covariance of the transposed matrix applied to a unit vector has
reference matrix `τ V(ζ)` when the matrix-entry reference tensor is `τ C`. -/
theorem abs_projectedCovariance_sub_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Mat d} (hT : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ)
    {ζ : Vec d} (hζ : vecNorm ζ = 1) {τ e : ℝ}
    (hcov : ∀ i j m n : Fin d,
      |(∫ ω, T ω i j * T ω m n ∂μ) - τ * freshC d i j m n| ≤ e) (j n : Fin d) :
    |(∫ ω, matVecMul (matTranspose (T ω)) ζ j * matVecMul (matTranspose (T ω)) ζ n ∂μ) -
      τ * freshV ζ j n| ≤ (d : ℝ) ^ 2 * e := by
  have hf (ω : Ω) (b : Fin d) : matVecMul (matTranspose (T ω)) ζ b =
      ∑ a, ζ a * T ω a b := by
    simp only [matVecMul, matTranspose, Matrix.transpose_apply, mul_comm (ζ _)]
  simp_rw [hf]
  rw [integral_linear_mul_linear (fun i ↦ hT i j) (fun i ↦ hT i n)]
  have href : τ * freshV ζ j n = ∑ i, ∑ m, ζ i * ζ m * (τ * freshC d i j m n) := by
    rw [freshV_eq_sum_freshC (C := freshC d) (V := freshV ζ) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [href]
  exact abs_weighted_sum_sub_le hζ (fun i m ↦ hcov i j m n)

/-- The exponent in the vector Taylor expansion is stable under an
entrywise error in the projected covariance. -/
theorem abs_covarianceGenerator_sub_growth_le_of_one_le {d : ℕ} (hd : 2 ≤ d) {ζ : Vec d}
    (hζ : vecNorm ζ = 1) {G : Mat d} {τ e p : ℝ} (he : 0 ≤ e) (hp : 1 ≤ p)
    (hG : ∀ i j, |G i j - τ * freshV ζ i j| ≤ e) :
    |p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ) -
      growthExponent d p * τ| ≤ p ^ 2 * (d : ℝ) ^ 2 * e := by
  have hζ₂ : vecNormSq ζ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  have htr := trace_freshV hd (ζ := ζ) (V := freshV ζ) (fun _ _ ↦ rfl)
  have hquad := vecDot_matVecMul_freshV hd (ζ := ζ) (V := freshV ζ) (fun _ _ ↦ rfl)
  rw [hζ₂] at htr hquad
  have htrace : |G.trace - τ| ≤ (d : ℝ) * e := by
    rw [show τ = τ * (freshV ζ).trace by rw [htr, mul_one]]
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum (g := fun _ ↦ e) fun i _ ↦ hG i i).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hq : |vecDot ζ (matVecMul G ζ) - τ / ((d : ℝ) + 2)| ≤ (d : ℝ) ^ 2 * e := by
    have hexpand (H : Mat d) : vecDot ζ (matVecMul H ζ) =
        ∑ i, ∑ j, ζ i * ζ j * H i j := by
      unfold vecDot matVecMul
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show τ / ((d : ℝ) + 2) = τ * vecDot ζ (matVecMul (freshV ζ) ζ) by
      rw [hquad, one_pow, mul_one_div]]
    rw [hexpand G]
    have href : τ * vecDot ζ (matVecMul (freshV ζ) ζ) =
        ∑ i, ∑ j, ζ i * ζ j * (τ * freshV ζ i j) := by
      rw [hexpand]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [href]
    exact abs_weighted_sum_sub_le hζ hG
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 ≤ p := by linarith
  have hexp : growthExponent d p * τ = p / 2 * τ + p * (p - 2) / 2 * (τ / ((d : ℝ) + 2)) := by
    unfold growthExponent
    field_simp
    ring
  rw [hexp, show p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ) -
      (p / 2 * τ + p * (p - 2) / 2 * (τ / ((d : ℝ) + 2))) =
      p / 2 * (G.trace - τ) + p * (p - 2) / 2 *
        (vecDot ζ (matVecMul G ζ) - τ / ((d : ℝ) + 2)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ p / 2 by positivity)]
  have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h := mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith only [hd']) (Nat.cast_nonneg (α := ℝ) d)
    nlinarith only [h]
  have htr' := htrace.trans (mul_le_mul_of_nonneg_right hdle he)
  calc
    _ ≤ p / 2 * ((d : ℝ) ^ 2 * e) + |p * (p - 2) / 2| * ((d : ℝ) ^ 2 * e) :=
      add_le_add (mul_le_mul_of_nonneg_left htr' (by positivity)) (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = (p / 2 + |p * (p - 2) / 2|) * ((d : ℝ) ^ 2 * e) := by ring
    _ ≤ p ^ 2 * ((d : ℝ) ^ 2 * e) := mul_le_mul_of_nonneg_right (show p / 2 + |p * (p - 2) / 2| ≤ p ^ 2 by
      have h : |p - 2| ≤ p := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_div, abs_mul, abs_of_nonneg hp0, abs_two]
      have h₁ := mul_le_mul_of_nonneg_left h hp0
      have h₂ := mul_le_mul_of_nonneg_left hp hp0
      linarith only [h₁, h₂]) (by positivity)
    _ = _ := by ring

theorem abs_covarianceGenerator_sub_growth_le {d : ℕ} (hd : 2 ≤ d) {ζ : Vec d}
    (hζ : vecNorm ζ = 1) {G : Mat d} {τ e p : ℝ} (he : 0 ≤ e) (hp : 2 ≤ p)
    (hG : ∀ i j, |G i j - τ * freshV ζ i j| ≤ e) :
    |p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ) -
      growthExponent d p * τ| ≤ p ^ 2 * (d : ℝ) ^ 2 * e := by
  exact abs_covarianceGenerator_sub_growth_le_of_one_le hd hζ he (by linarith) hG

end AnomalousScaling.Fresh
