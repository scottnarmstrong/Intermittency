module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real inequalities for the Hölder seminorm of a shell

Pure real-variable estimates behind Lemma 5.2 (`05:29-30`): the interpolation inequality `[f]_α ≤ A^{1-α} B^α` for
`|Δ f| ≤ min (A, B |x - y|)`, and its two uses (small shells, `k ≤ l`, and large shells, `k > l`), after
multiplication by the prefactor `ν⁻¹ 3^{γ l / 2}`.
-/

public section

namespace LagrangianIntermittency

/-- `Δ ≤ A` and `Δ ≤ B t` give `Δ / t^α ≤ A^{1-α} B^α`. -/
theorem listream_interp {Δ A B t α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hΔ : 0 ≤ Δ) (hA : Δ ≤ A)
    (hB : Δ ≤ B * t) (ht : 0 < t) : Δ / t ^ α ≤ A ^ (1 - α) * B ^ α := by
  have hA0 : 0 ≤ A := hΔ.trans hA
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left (hΔ.trans hB) ht
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  rw [div_le_iff₀ htα]
  rcases hΔ.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)) htα.le
  have e : Δ = Δ ^ (1 - α) * Δ ^ α := by rw [← Real.rpow_add h]; simp
  calc Δ = Δ ^ (1 - α) * Δ ^ α := e
    _ ≤ A ^ (1 - α) * (B * t) ^ α :=
        mul_le_mul (Real.rpow_le_rpow hΔ hA (by linarith)) (Real.rpow_le_rpow hΔ hB hα.le)
          (Real.rpow_nonneg hΔ _) (Real.rpow_nonneg hA0 _)
    _ = A ^ (1 - α) * B ^ α * t ^ α := by rw [Real.mul_rpow hB0 ht.le]; ring

private theorem listream_three_pow (x y : ℝ) : (3 : ℝ) ^ x * (3 : ℝ) ^ y = (3 : ℝ) ^ (x + y) :=
  (Real.rpow_add (by norm_num) x y).symm

/-- Shells below the scale `l` (any `k`, but useful for `k ≤ l`): after the prefactor `ν⁻¹ 3^{γ l/2}`, the interpolation
bound is `2 d² a 3^{-(γ/2)(l-k)} s`, where `W = 3^{γ k} s` bounds the shell and `3^{-k} W` its
gradient. -/
theorem listream_core_small {γ ν a D s Δ t : ℝ} {k l : ℤ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (hν : 0 < ν) (ha : ν⁻¹ * (3 : ℝ) ^ (γ * l) ≤ a) (hD : 1 ≤ D) (hs : 0 ≤ s) (hΔ : 0 ≤ Δ)
    (ht : 0 < t) (hA : Δ ≤ 2 * ((3 : ℝ) ^ (γ * k) * s))
    (hB : Δ ≤ D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (γ * k) * s) * t) :
    ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (Δ / t ^ (γ / 2)) ≤
      2 * D ^ 2 * a * (3 : ℝ) ^ (-(γ / 2) * ((l : ℝ) - k)) * s := by
  have hW : 0 ≤ (3 : ℝ) ^ (γ * k) * s := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hs
  set W := (3 : ℝ) ^ (γ * k) * s with hWdef
  have hα : 0 < γ / 2 := by linarith
  have hα1 : γ / 2 ≤ 1 := by linarith
  have hi := listream_interp hα hα1 hΔ hA hB ht
  have h3k : 0 ≤ (3 : ℝ) ^ (-(k : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hB0 : 0 ≤ D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) := by positivity
  have hmix : (2 * W) ^ (1 - γ / 2) * (D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * W) ^ (γ / 2) ≤
      2 * D ^ 2 * (3 : ℝ) ^ (-(γ / 2 * k)) * W := by
    rw [Real.mul_rpow (by norm_num) hW, Real.mul_rpow hB0 hW, Real.mul_rpow (by positivity) h3k,
      ← Real.rpow_mul (by norm_num)]
    have hWW : W ^ (1 - γ / 2) * W ^ (γ / 2) = W := by
      rw [← Real.rpow_add' hW (by linarith)]; simp
    have h2 : (2 : ℝ) ^ (1 - γ / 2) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - γ / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h4 : (D ^ 2) ^ (γ / 2) ≤ D ^ 2 := by
      calc (D ^ 2) ^ (γ / 2) ≤ (D ^ 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hD) hα1
        _ = D ^ 2 := Real.rpow_one _
    have e : (2 : ℝ) ^ (1 - γ / 2) * W ^ (1 - γ / 2) * ((D ^ 2) ^ (γ / 2) *
        (3 : ℝ) ^ (-(k : ℝ) * (γ / 2)) * W ^ (γ / 2)) =
        ((2 : ℝ) ^ (1 - γ / 2) * (D ^ 2) ^ (γ / 2)) * (3 : ℝ) ^ (-(k : ℝ) * (γ / 2)) *
          (W ^ (1 - γ / 2) * W ^ (γ / 2)) := by ring
    rw [e, hWW, show -(γ / 2 * k) = -(k : ℝ) * (γ / 2) by ring]
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (-(k : ℝ) * (γ / 2))
    have := mul_le_mul h2 h4 (by positivity) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      (-(k : ℝ) * (γ / 2)))
    have h6 := mul_le_mul_of_nonneg_right h5 hW
    calc _ ≤ _ := h6
      _ = _ := by ring
  have hK : 0 ≤ ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) := by positivity
  have h3 : (3 : ℝ) ^ (γ * l / 2) * (3 : ℝ) ^ (-(γ / 2 * k)) * (3 : ℝ) ^ (γ * k) =
      (3 : ℝ) ^ (γ * l) * (3 : ℝ) ^ (-(γ / 2) * ((l : ℝ) - k)) := by
    rw [listream_three_pow, listream_three_pow, listream_three_pow]; congr 1; ring
  calc ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (Δ / t ^ (γ / 2))
      ≤ ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (2 * D ^ 2 * (3 : ℝ) ^ (-(γ / 2 * k)) * W) :=
        mul_le_mul_of_nonneg_left (hi.trans hmix) hK
    _ = 2 * D ^ 2 * (ν⁻¹ * (3 : ℝ) ^ (γ * l)) * (3 : ℝ) ^ (-(γ / 2) * ((l : ℝ) - k)) * s := by
        rw [hWdef]; linear_combination (2 * D ^ 2 * ν⁻¹ * s) * h3
    _ ≤ 2 * D ^ 2 * a * (3 : ℝ) ^ (-(γ / 2) * ((l : ℝ) - k)) * s := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (-(γ / 2) * ((l : ℝ) - k))
        gcongr

/-- Shells above the scale `l` (`l ≤ k`): the gradient bound `t ≤ √D 3^{l+1}` (diameter of the cube)
and `Δ ≤ B t` give `3 d² √d a 3^{-(γ/2)(k-l)} s` after the prefactor. -/
theorem listream_core_large {γ ν a D s Δ t : ℝ} {k l : ℤ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (hν : 0 < ν) (ha : ν⁻¹ * (3 : ℝ) ^ (γ * l) ≤ a) (hD : 1 ≤ D) (hs : 0 ≤ s)
    (ht : 0 < t) (hkl : l ≤ k) (htr : t ≤ Real.sqrt D * (3 : ℝ) ^ ((l : ℝ) + 1))
    (hB : Δ ≤ D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (γ * k) * s) * t) :
    ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (Δ / t ^ (γ / 2)) ≤
      3 * D ^ 2 * Real.sqrt D * a * (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l)) * s := by
  have hα : 0 < γ / 2 := by linarith
  have htα : 0 < t ^ (γ / 2) := Real.rpow_pos_of_pos ht _
  have hsD : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hD
  have hK : 0 ≤ ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) := by positivity
  have h1 : Δ / t ^ (γ / 2) ≤ D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (γ * k) * s) *
      t ^ (1 - γ / 2) := by
    rw [Real.rpow_sub ht, Real.rpow_one, mul_div_assoc']
    exact div_le_div_of_nonneg_right hB htα.le
  have h2 : t ^ (1 - γ / 2) ≤ Real.sqrt D * (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2)) := by
    calc t ^ (1 - γ / 2) ≤ (Real.sqrt D * (3 : ℝ) ^ ((l : ℝ) + 1)) ^ (1 - γ / 2) :=
          Real.rpow_le_rpow ht.le htr (by linarith)
      _ = Real.sqrt D ^ (1 - γ / 2) * (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
      _ ≤ Real.sqrt D * (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2)) := by
          gcongr
          calc Real.sqrt D ^ (1 - γ / 2) ≤ Real.sqrt D ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hsD (by linarith)
            _ = Real.sqrt D := Real.rpow_one _
  have hp : (0 : ℝ) ≤ (k : ℝ) - l := by simpa using hkl
  have h3 : (3 : ℝ) ^ (γ * l / 2) * (3 : ℝ) ^ (-(k : ℝ)) * (3 : ℝ) ^ (γ * k) *
      (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2)) ≤
      (3 : ℝ) ^ (γ * l) * (3 * (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l))) := by
    have e : (3 : ℝ) ^ (γ * l) * (3 * (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l))) =
        (3 : ℝ) ^ (γ * l + (1 + -(γ / 2) * ((k : ℝ) - l))) := by
      rw [← listream_three_pow, ← listream_three_pow, Real.rpow_one]
    rw [listream_three_pow, listream_three_pow, listream_three_pow, e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith [mul_nonneg hp (show (0 : ℝ) ≤ 1 - γ * 3 / 2 by linarith)]
  calc ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (Δ / t ^ (γ / 2))
      ≤ ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (D ^ 2 * (3 : ℝ) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (γ * k) * s) *
        (Real.sqrt D * (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hK
    _ = D ^ 2 * Real.sqrt D * ν⁻¹ * ((3 : ℝ) ^ (γ * l / 2) * (3 : ℝ) ^ (-(k : ℝ)) *
        (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (((l : ℝ) + 1) * (1 - γ / 2))) * s := by ring
    _ ≤ D ^ 2 * Real.sqrt D * ν⁻¹ * ((3 : ℝ) ^ (γ * l) *
        (3 * (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l)))) * s := by gcongr
    _ = 3 * D ^ 2 * Real.sqrt D * (ν⁻¹ * (3 : ℝ) ^ (γ * l)) *
        (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l)) * s := by ring
    _ ≤ 3 * D ^ 2 * Real.sqrt D * a * (3 : ℝ) ^ (-(γ / 2) * ((k : ℝ) - l)) * s := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (-(γ / 2) * ((k : ℝ) - l))
        gcongr

end LagrangianIntermittency
