module

public import AnomalousScaling.Prelim.Defs.Size

/-! # The size of the load of a cube ((e.fo.load))

Source: `sections/14-forced.tex:23-26`. The step from the Hölder bound of the load on a cube to its
sizes `δ_r` on the subsets, for any numbers `σ_r` with `σ_r⁻¹ ≤ K √γ 3^{-γ r}`. -/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling Algsuperdiff.Section4.Support
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **(e.fo.load).** If `[F]_{1/2} ≤ C 3^{L/2} c` on `x + □_L` and `σ_r⁻¹ ≤ K √γ 3^{-γ r}`, `r ≤ L`,
then `δ_r(S; F) ≤ K √γ 3^{(1-γ)L} C c` for every `S ⊆ x + □_L`. The printed decay factor
`3^{-(1/2-γ)(L-r)}` is dropped. -/
theorem sizeDelta_le_of_holder {d : ℕ} {γ K C c : ℝ} (hγ : γ ≤ 1 / 32) (hK : 0 < K) (hC : 0 < C)
    (hc : 0 ≤ c) {σ : ℤ → ℝ} {r L : ℤ} (hr : r ≤ L) (hσ₀ : 0 < σ r)
    (hσ : (σ r)⁻¹ ≤ K * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (r : ℝ)))) {x : Vec d} {S : Set (Vec d)}
    (hS : S ⊆ cube x L) {F : Vec d → Vec d}
    (hF : holderHalfSeminorm (cube x L) F ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((L : ℝ) / 2) * c)) :
    sizeDelta σ r S F ≤
      ENNReal.ofReal (K * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * (C * c)) := by
  refine (mul_le_mul' le_rfl ((holderHalfSeminorm_mono hS F).trans hF)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : (3 : ℝ) ^ (-(γ * (r : ℝ))) * (3 : ℝ) ^ ((r : ℝ) / 2) * (3 : ℝ) ^ ((L : ℝ) / 2) ≤
      (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_left (Int.cast_le.2 hr : (r : ℝ) ≤ L)
      (by linarith only [hγ] : 0 ≤ 1 / 2 - γ)
    linarith only [this]
  calc _ ≤ K * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (r : ℝ))) * (3 : ℝ) ^ ((r : ℝ) / 2) *
        (C * (3 : ℝ) ^ ((L : ℝ) / 2) * c) := by gcongr
    _ = K * Real.sqrt γ * (C * c) *
        ((3 : ℝ) ^ (-(γ * (r : ℝ))) * (3 : ℝ) ^ ((r : ℝ) / 2) * (3 : ℝ) ^ ((L : ℝ) / 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end ScalarMultifractal.Forced
