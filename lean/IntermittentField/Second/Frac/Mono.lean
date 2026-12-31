module

public import IntermittentField.Second.Frac.Energy
import IntermittentField.Inviscid.Negative.Cells

/-!
# Monotonicity in the order on the unit cube

On `D` (of diameter `√d`) the Gagliardo seminorm and the intrinsic norm increase with the order:
`𝔥_s(ψ; D) ≤ max(1, d^{(s'-s)/2}) 𝔥_{s'}(ψ; D)` for `0 < s ≤ s'`, so that
`‖·‖_{H^{1/8}(D)} ≤ C ‖·‖_{H^{1/4}(D)} ≤ C ‖·‖_{H^{3/4}(D)}` (10:40).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

variable {d : ℕ}

/-- The kernel comparison on `D` for orders `s ≤ s'`. -/
private theorem sofrac_kernel_le {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') {x y : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (hy : y ∈ cube (0 : Vec d) 0) :
    ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (max 1 ((d : ℝ) ^ (s' - s))) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s')) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h0 := vecNorm_nonneg (x - y)
  have hsq := sofrac_vecNorm_sub_sq_le hx hy
  generalize vecNorm (x - y) = r at *
  rcases h0.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (lt_max_of_lt_left one_pos)).ne']
  · rw [ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : r ^ (-((d : ℝ) + 2 * s)) = r ^ (2 * (s' - s)) * r ^ (-((d : ℝ) + 2 * s')) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have h2 : r ^ (2 * (s' - s)) ≤ (d : ℝ) ^ (s' - s) := by
      calc r ^ (2 * (s' - s)) = (r ^ 2) ^ (s' - s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
        _ ≤ (d : ℝ) ^ (s' - s) := Real.rpow_le_rpow (by positivity) hsq (by linarith)
    rw [h1]
    exact mul_le_mul_of_nonneg_right (h2.trans (le_max_right _ _)) (by positivity)

/-- **Monotonicity of the Gagliardo seminorm in the order on `D`.** -/
theorem sofrac_seminorm_mono {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') (ψ : Vec d → Vec d) :
    fracSeminorm s (cube (0 : Vec d) 0) ψ ≤
      ENNReal.ofReal ((max 1 ((d : ℝ) ^ (s' - s))) ^ (1 / 2 : ℝ)) *
        fracSeminorm s' (cube (0 : Vec d) 0) ψ := by
  unfold fracSeminorm
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' ivneg_measurableSet_cube fun x hx => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' ivneg_measurableSet_cube fun y hy => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (sofrac_kernel_le hs hss hx hy)

/-- **Monotonicity of the intrinsic norm in the order on `D`**: `‖ψ‖_{W^{s,2}(D)} ≤ K ‖ψ‖_{W^{s',2}(D)}`
for `0 < s ≤ s'`, `K = K(d, s' - s)`; the seminorm of order `s` is then finite as well. -/
theorem sofrac_fullNorm_mono {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ : Vec d → Vec d, fracSeminorm s' (cube (0 : Vec d) 0) ψ ≠ ⊤ →
      fracSeminorm s (cube (0 : Vec d) 0) ψ ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) ψ ≤ K * fracFullNorm s' 0 (cube (0 : Vec d) 0) ψ := by
  set κ : ℝ := (max 1 ((d : ℝ) ^ (s' - s))) ^ (1 / 2 : ℝ) with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  refine ⟨κ, by linarith, fun ψ hfin => ?_⟩
  have hle := sofrac_seminorm_mono hs hss ψ
  have hne : fracSeminorm s (cube (0 : Vec d) 0) ψ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  refine ⟨hne, ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
  unfold fracFullNorm
  simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  nlinarith [Real.sqrt_nonneg (volumeAverage (cube (0 : Vec d) 0) fun y => vecNormSq (ψ y)),
    ENNReal.toReal_nonneg (a := fracSeminorm s' (cube (0 : Vec d) 0) ψ)]

end IntermittentField
