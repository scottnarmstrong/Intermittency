module

public import MatrixChaos.Comparisons.CRVTwoPoint.Normalized
public import MatrixChaos.Comparisons.CRVTwoPoint.Pair
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Matrix

/-! # The normalized exponential of a shifted matrix

Uniform bound and limit of `s^{-(d-1)/2} H(X + s a_u)`, `a_u = crvA θ u`, when `X` is of lower
order than `s`. -/

public section

open Matrix Filter Topology

namespace MatrixChaos.Comparisons

variable {d : ℕ} {θ : ℝ}

/-- `|a_u|_F ≤ |1 + θ| + |θ| √d` for a unit vector `u`. -/
theorem frobNorm_crvA_le (θ : ℝ) {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) :
    frobNorm (crvA θ u) ≤ |1 + θ| + |θ| * √d := by
  have h1 : frobNorm (vecMulVec u u) = 1 := by
    have h : frobNorm (vecMulVec u u) ^ 2 = 1 := by
      rw [frobNorm_sq_eq_sum_entries]
      have e (i j : Fin d) : vecMulVec u u i j ^ 2 = (u i * u i) * (u j * u j) := by
        rw [vecMulVec_apply]; ring
      simp only [e, ← Finset.mul_sum, ← Finset.sum_mul]
      change (u ⬝ᵥ u) * (u ⬝ᵥ u) = 1
      rw [hu, one_mul]
    exact (pow_eq_one_iff_of_nonneg (frobNorm_nonneg _) two_ne_zero).1 h
  have e : crvA θ u = (1 + θ) • vecMulVec u u + (-θ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [crvA, hu, mul_one, neg_smul, sub_eq_add_neg]
  rw [e]
  refine (frobNorm_add_le _ _).trans_eq ?_
  rw [frobNorm_smul_eq, frobNorm_smul_eq, h1, mul_one, abs_neg, frobNorm_one_eq]

theorem crvAdd_transpose {X : Matrix (Fin d) (Fin d) ℝ} (hX : Xᵀ = X) (c : ℝ) (u : Fin d → ℝ) :
    (X + c • crvA θ u)ᵀ = X + c • crvA θ u := by
  rw [transpose_add, transpose_smul, hX, crvA_transpose]

/-- Uniform bound for the rescaled entries of `H(X + s a_u)` when `|X| ≤ s B`. -/
theorem exists_crvH_shift_le (hd : 0 < d) (θ : ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ (s B : ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ), 1 ≤ s → 0 ≤ B → Xᵀ = X →
      frobNorm X ≤ s * B → u ⬝ᵥ u = 1 → ∀ i j,
      |(s ^ (((d : ℝ) - 1) / 2))⁻¹ * crvH (X + s • crvA θ u) i j| ≤ C * Real.exp (c * B) := by
  obtain ⟨C, hC, h⟩ := exists_abs_crvH_le hd
  set ρ : ℝ := ((d : ℝ) - 1) / 2 with hρd
  have hρ : 0 ≤ ρ := by
    have : (1 : ℝ) ≤ d := mod_cast hd
    rw [hρd]; linarith
  set A : ℝ := |1 + θ| + |θ| * √d with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C * (1 + A) ^ ρ, ρ, by positivity, hρ, fun s B X u hs hB hX hXB hu i j => ?_⟩
  have hs0 : 0 < s := by linarith
  have h1 : frobNorm (X + s • crvA θ u) ≤ s * B + s * A := by
    refine (frobNorm_add_le _ _).trans (add_le_add hXB ?_)
    rw [frobNorm_smul_eq, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left (frobNorm_crvA_le θ hu) hs0.le
  have h2 : 1 + frobNorm (X + s • crvA θ u) ≤ s * ((1 + A) * Real.exp B) := by
    have h3 : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    have h4 : 1 + (B + A) ≤ (1 + A) * (1 + B) := by nlinarith
    have h5 : (1 + A) * (1 + B) ≤ (1 + A) * Real.exp B :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    calc _ ≤ s * (1 + (B + A)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h5) hs0.le
  have h3 : (1 + frobNorm (X + s • crvA θ u)) ^ ρ ≤ s ^ ρ * ((1 + A) ^ ρ * Real.exp (ρ * B)) := by
    refine (Real.rpow_le_rpow (by linarith [frobNorm_nonneg (X + s • crvA θ u)]) h2 hρ).trans_eq ?_
    rw [Real.mul_rpow hs0.le (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.exp_mul, mul_comm B]
  have hr := Real.rpow_pos_of_pos hs0 ρ
  rw [abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr]
  refine (h _ (crvAdd_transpose hX s u) i j).trans ((mul_le_mul_of_nonneg_left h3 hC.le).trans_eq ?_)
  ring

/-- Limit of the rescaled entries of `H(X_s + s a_u)` when `|X_s| ≤ √s B`. -/
theorem exists_tendsto_crvH_shift (hd : 0 < d) (hθ : -1 < θ) : ∃ κ : ℝ, 0 < κ ∧
    ∀ (X : ℝ → Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (u : Fin d → ℝ), u ⬝ᵥ u = 1 →
      (∀ᶠ s in atTop, (X s)ᵀ = X s ∧ frobNorm (X s) ≤ √s * B) → ∀ i j,
      Tendsto (fun s => (s ^ (((d : ℝ) - 1) / 2))⁻¹ * crvH (X s + s • crvA θ u) i j) atTop
        (𝓝 (κ * (u i * u j))) := by
  obtain ⟨κ, hκ, h⟩ := exists_tendsto_crvH hd (a := 1 + θ) (by linarith)
  refine ⟨κ, hκ, fun X B u hu hX => h _ u (fun s => -(s * θ)) (fun s => √s * B) hu ?_ ?_⟩
  · filter_upwards [hX] with s hs
    refine ⟨crvAdd_transpose hs.1 s u, fun w => ?_⟩
    have e : w ⬝ᵥ (X s + s • crvA θ u) *ᵥ w - s * (1 + θ) * (w ⬝ᵥ u) ^ 2 -
        -(s * θ) * (w ⬝ᵥ w) = w ⬝ᵥ X s *ᵥ w := by
      rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, crvA_quad, hu, smul_eq_mul]
      ring
    rw [e]
    exact (abs_crvQuad_le _ _).trans (mul_le_mul_of_nonneg_right hs.2
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  · have h1 : Tendsto (fun s : ℝ => B * (√s)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul B
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h2 := Real.sqrt_pos.2 hs
    have h3 := Real.mul_self_sqrt hs.le
    rw [eq_div_iff hs.ne']
    nth_rw 2 [← h3]
    field_simp

end MatrixChaos.Comparisons
