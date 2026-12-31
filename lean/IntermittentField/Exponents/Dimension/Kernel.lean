module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The energy kernel `|x - y|^{-α}` against the dyadic-triadic shells

Deterministic part of Theorem 3.4(f) (`sections/08-exponents.tex:314`): on `Vec d` (sup norm) the
Euclidean kernel `|x - y|^{-α}` is at most `3^{2α} + ∑_n 3^{α(n+3)} 1{‖x - y‖_∞ ≤ 3^{-(n+2)}}`,
both sides being infinite on the diagonal.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- The sup norm is at most the Euclidean norm. -/
theorem norm_le_vecNorm (x : Vec d) : ‖x‖ ≤ Book.Ch02.vecNorm x := by
  unfold Book.Ch02.vecNorm
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The Euclidean norm is at most `√d` times the sup norm. -/
theorem vecNorm_le_sqrt_mul_norm (x : Vec d) : Book.Ch02.vecNorm x ≤ Real.sqrt d * ‖x‖ := by
  unfold Book.Ch02.vecNorm
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = (Real.sqrt d * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; simp

/-- The shell `{‖x - y‖_∞ ≤ 3^{-(n+2)}}`. -/
@[expose] def shell (d n : ℕ) : Set (Vec d × Vec d) :=
  {p | ‖p.1 - p.2‖ ≤ ((3 : ℝ) ^ (n + 2))⁻¹}

theorem isClosed_shell (d n : ℕ) : IsClosed (shell d n) :=
  isClosed_le (by fun_prop) continuous_const

/-- The kernel bound: for `α > 0`, `|x - y|^{-α} ≤ 3^{2α} + ∑_n 3^{α(n+3)} 1_{shell n}(x, y)`. -/
theorem kernel_le (α : ℝ) (hα : 0 < α) (x y : Vec d) :
    ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) +
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (shell d n).indicator 1 (x, y) := by
  have hmono : ∀ n : ℕ, 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) := fun n => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
  by_cases hxy : x = y
  · subst hxy
    have h0 : Book.Ch02.vecNorm (0 : Vec d) = 0 := by simp [Book.Ch02.vecNorm]
    rw [sub_self, h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    refine le_trans ?_ le_add_self
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => by simp [shell, hmono n]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hv : ‖x - y‖ ≤ Book.Ch02.vecNorm (x - y) := norm_le_vecNorm _
  have hL : ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ≤
      ENNReal.ofReal (‖x - y‖ ^ (-α)) := by
    rw [ENNReal.ofReal_rpow_of_pos (hr.trans_le hv)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hv (by linarith))
  refine hL.trans ?_
  by_cases hbig : 1 / 9 < ‖x - y‖
  · refine le_trans ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((3 : ℝ) ^ (2 * α)) = (1 / 9) ^ (-α) := by
      rw [show (1 / 9 : ℝ) = (3 ^ (2 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by positivity)]
      ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hbig.le (by linarith)
  have hbig := not_lt.1 hbig
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 9 * ‖x - y‖) (y := 1 / 3)
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  have e1 : ((1 : ℝ) / 3) ^ n = 9 * ((3 : ℝ) ^ (n + 2))⁻¹ := by
    rw [pow_add, one_div, inv_pow]; field_simp; norm_num
  have e2 : ((1 : ℝ) / 3) ^ (n + 1) = 9 * ((3 : ℝ) ^ (n + 3))⁻¹ := by
    rw [one_div, inv_pow, pow_succ]
    rw [show (3 : ℝ) ^ (n + 3) = 3 ^ n * 27 by ring]; field_simp; norm_num
  have hmem : (x, y) ∈ shell d n := by
    show ‖x - y‖ ≤ ((3 : ℝ) ^ (n + 2))⁻¹
    rw [e1] at hn2
    linarith
  have hlow : ((3 : ℝ) ^ (n + 3))⁻¹ < ‖x - y‖ := by
    rw [e2] at hn1; linarith
  have hpow : ‖x - y‖ ^ (-α) ≤ (3 : ℝ) ^ (α * (n + 3)) := by
    have h3 : ((3 : ℝ) ^ (n + 3))⁻¹ = (3 : ℝ) ^ (-((n : ℝ) + 3)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]; push_cast; rfl
    calc ‖x - y‖ ^ (-α) ≤ (((3 : ℝ) ^ (n + 3))⁻¹) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (by linarith)
      _ = (3 : ℝ) ^ (α * (n + 3)) := by
          rw [h3, ← Real.rpow_mul (by norm_num)]; ring_nf
  calc ENNReal.ofReal (‖x - y‖ ^ (-α)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (shell d n).indicator 1 (x, y) := by
        rw [Set.indicator_of_mem hmem]; simpa using ENNReal.ofReal_le_ofReal hpow
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (shell d n).indicator 1 (x, y) :=
        ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) *
          (shell d n).indicator 1 (x, y)) n
    _ ≤ _ := le_add_self

end IntermittentField.Dimension
