module

public import QuenchedIntermittency.Common.Rates.LogRate
public import QuenchedIntermittency.Separation.Growth.Errors.Scales

/-! # The finite-depth bound at large depth

The integer number of active shells in Proposition 10.3 differs from
`(k + 2) / Ds` by a bounded amount. This gives the eventual exponential
bound used in Theorem 3.10, including at the higher moment orders.
-/

public section

open Filter

namespace QuenchedIntermittency.Separation

/-- An exponential bound at the limiting rate minus any positive loss,
uniform in the bottom scale of a window of depth `k + 2`. -/
theorem qisep_depth_lower (d : ℕ) (hd : 0 < d) {L Ds : ℤ} (hDs : 0 < Ds)
    (p B : ℝ) {A : ℝ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℤ,
      (3 : ℝ) ^ ((A / ((Ds : ℝ) * Real.log 3) - ((d : ℝ) + 2 * B / Real.log 3) - ε) *
        ((k : ℝ) + 2)) ≤
      (4 * Real.sqrt (d : ℝ)) ^ (-p) * (3 : ℝ) ^ (-(d * (k : ℝ))) *
        Real.exp (A * (qigrowA_count n (n + 2 + k) L Ds : ℝ) - 2 * B * ((k : ℝ) + 3)) := by
  let W : ℝ := 4 * Real.sqrt (d : ℝ)
  have hW : 0 < W := by
    have : 0 < (d : ℝ) := by exact_mod_cast hd
    dsimp only [W]
    positivity
  have hD : 0 < (Ds : ℝ) := by exact_mod_cast hDs
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let loss : ℝ := A * (((L : ℝ) + 2) / Ds + 1) + 2 * B + p * Real.log W
  have hscale : Tendsto (fun k : ℕ ↦ ε * Real.log 3 * ((k : ℝ) + 2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos hε hlog)
  filter_upwards [hscale.eventually_ge_atTop loss] with k hk n
  let S := qigrowA_count n (n + 2 + k) L Ds
  have hcount : ((k : ℝ) - L) / Ds - 1 ≤ (S : ℝ) := by
    have hs : S = ((k : ℤ) - L) / Ds := by
      unfold S qigrowA_count
      congr 1
      ring
    have hm := Int.emod_lt_of_pos ((k : ℤ) - L) hDs
    rw [Int.emod_def, ← hs] at hm
    have hc : (k : ℝ) - L - (Ds : ℝ) * S < Ds := by exact_mod_cast hm
    linarith only [(div_lt_iff₀ hD).2 (show (k : ℝ) - L < ((S : ℝ) + 1) * Ds by linarith only [hc])]
  have hfloor := mul_le_mul_of_nonneg_left hcount hA
  have hrate : (A / ((Ds : ℝ) * Real.log 3) - ((d : ℝ) + 2 * B / Real.log 3) - ε) *
      ((k : ℝ) + 2) * Real.log 3 ≤
      -p * Real.log W + (-(d * (k : ℝ))) * Real.log 3 + (A * (S : ℝ) - 2 * B * ((k : ℝ) + 3)) := by
    change loss ≤ ε * Real.log 3 * ((k : ℝ) + 2) at hk
    dsimp only [loss] at hk
    rw [show (A / ((Ds : ℝ) * Real.log 3) - ((d : ℝ) + 2 * B / Real.log 3) - ε) *
        ((k : ℝ) + 2) * Real.log 3 =
        A * (((k : ℝ) - L) / Ds) + A * (((L : ℝ) + 2) / Ds) -
          d * ((k : ℝ) + 2) * Real.log 3 - 2 * B * ((k : ℝ) + 2) -
            ε * Real.log 3 * ((k : ℝ) + 2) by
      field_simp
      ring]
    have hdlog : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) hlog.le
    linarith only [hfloor, hk, hdlog]
  change _ ≤ W ^ (-p) * (3 : ℝ) ^ (-(d * (k : ℝ))) *
    Real.exp (A * (S : ℝ) - 2 * B * ((k : ℝ) + 3))
  rw [Real.rpow_def_of_pos hW, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm (Real.log 3), mul_comm (Real.log W)] using hrate)

/-- An eventual exponential lower bound passes to higher orders under the
power-mean inequality, with the rate multiplied by the ratio of orders. -/
theorem qisep_power_rate_lower {x y : ℕ → ENNReal} {a s : ℝ} (hs : 0 < s)
    (hxy : ∀ k, x k ^ s ≤ y k)
    (hx : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ ((a - ε) * ((k : ℝ) + 2))) ≤ x k) :
    (↑(s * a) : EReal) ≤ liminf (fun k : ℕ ↦
      ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  apply Common.qicommon_liminf_logRate_ge
  intro ε hε
  filter_upwards [hx (ε / s) (div_pos hε hs)] with k hk
  refine le_trans ?_ ((ENNReal.rpow_le_rpow hk hs.le).trans (hxy k))
  rw [ENNReal.ofReal_rpow_of_pos (p := s) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact le_of_eq (congrArg (fun t : ℝ ↦ ENNReal.ofReal ((3 : ℝ) ^ t)) (by field_simp))

end QuenchedIntermittency.Separation
