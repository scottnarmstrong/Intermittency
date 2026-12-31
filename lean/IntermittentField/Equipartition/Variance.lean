module

public import IntermittentField.Frozen.Defs.cubeMatrix

/-! The finite-cell variance estimate in the first step of equipartition. -/

public section

open Homogenization
open Homogenization.Book.Ch02
open scoped BigOperators

namespace IntermittentField

/-- An energy dominating the gradient square in each cell is close to the energy of the
mean slope when the total excess is small. The bound holds for every individual cell. -/
theorem equi_cell_abs_sub_le {d : ℕ} {ι : Type*} [Fintype ι] (j : ι)
    (v : ι → Vec d) (D : ι → ℝ) (e : Vec d) (he : vecNorm e = 1)
    (hmean : ∑ i, v i = (Fintype.card ι : ℝ) • e)
    {θ : ℝ} (hθ : 0 ≤ θ) (hD : ∀ i, θ * vecNorm (v i) ^ 2 ≤ D i) :
    let S := (∑ i, D i) - (Fintype.card ι : ℝ) * θ
    0 ≤ S ∧ |D j - θ| ≤ S + 2 * Real.sqrt (θ * S) := by
  classical
  intro S
  have he' : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
  have hpolar (i : ι) :
      vecNormSq (v i) = vecNormSq (v i - e) + 2 * vecDot e (v i - e) + 1 := by
    rw [← he']
    simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsum : ∑ i, vecDot e (v i - e) = 0 := by
    have hz : (∑ i, (v i - e)) = (0 : Vec d) := by
      rw [Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.card_univ]
      ext k
      change (Fintype.card ι : ℝ) * e k - (Fintype.card ι • e k) = 0
      rw [nsmul_eq_mul, sub_self]
    simp only [vecDot]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.mul_sum]
    have hk := congrFun hz k
    rw [Finset.sum_apply, Pi.zero_apply] at hk
    change e k * (∑ i, (v i - e) k) = 0
    rw [hk, mul_zero]
  let T (i : ι) := D i - θ * vecNormSq (v i) + θ * vecNormSq (v i - e)
  have hT (i : ι) : 0 ≤ T i := by
    have hi := hD i
    rw [vecNorm_sq_eq_vecNormSq] at hi
    exact add_nonneg (sub_nonneg.mpr hi) (mul_nonneg hθ (vecNormSq_nonneg _))
  have hTS : ∑ i, T i = S := by
    simp only [T, S, hpolar, mul_add, mul_one]
    have heq (i : ι) : D i - (θ * vecNormSq (v i - e) +
        θ * (2 * vecDot e (v i - e)) + θ) + θ * vecNormSq (v i - e) =
          D i - θ - (θ * 2) * vecDot e (v i - e) := by ring
    simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hj : T j ≤ S := hTS ▸ Finset.single_le_sum (fun i _ ↦ hT i) (Finset.mem_univ j)
  have hS : 0 ≤ S := (hT j).trans hj
  have hquad : θ * vecNormSq (v j - e) ≤ S := by
    have h := hD j
    rw [vecNorm_sq_eq_vecNormSq] at h
    linarith only [show T j ≤ S from hj, h]
  have hs : θ * vecNorm (v j - e) ≤ Real.sqrt (θ * S) := by
    apply (sq_le_sq₀ (mul_nonneg hθ (vecNorm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hθ hS), mul_pow, vecNorm_sq_eq_vecNormSq, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hquad hθ
  have hd : D j - θ = T j + (2 * θ) * vecDot e (v j - e) := by
    dsimp only [T]
    rw [hpolar]
    ring
  refine ⟨hS, ?_⟩
  rw [hd]
  calc
    _ ≤ |T j| + |(2 * θ) * vecDot e (v j - e)| := abs_add_le _ _
    _ ≤ S + 2 * Real.sqrt (θ * S) := by
      rw [abs_of_nonneg (hT j), abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hθ)]
      have hc := abs_vecDot_le_vecNorm_mul_vecNorm e (v j - e)
      rw [he, one_mul] at hc
      exact add_le_add hj ((mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)))

end IntermittentField
