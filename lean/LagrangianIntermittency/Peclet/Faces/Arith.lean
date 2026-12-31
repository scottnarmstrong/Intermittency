module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Arithmetic of the upper bound of Proposition 3.14 (`sections/05-peclet.tex:123`)

`p A_d(q)/q ≤ (1 + 2/h) A_d(p)` for `q = p h/(h-1)`, `h ≥ 2`; the admissible exponential moment
`λ = p h log 3/4` of the Hölder scale; and the collection of the constants. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

theorem lifaces_ratio_le (d : ℕ) {p h : ℝ} (hp : 0 < p) (hh : 2 ≤ h) :
    p * (growthExponent d (p * h / (h - 1)) / (p * h / (h - 1))) ≤ (1 + 2 / h) * growthExponent d p := by
  have hh1 : 0 < h - 1 := by linarith
  have hh0 : 0 < h := by linarith
  unfold growthExponent
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : p * h / (h - 1) = p + p / (h - 1) := by field_simp; ring
  rw [hq]
  have hq0 : 0 < p + p / (h - 1) := by positivity
  have h1 : p / (h - 1) ≤ 2 * p / h := by
    rw [div_le_div_iff₀ hh1 hh0]; nlinarith
  have e : (p + p / (h - 1)) * (p + p / (h - 1) + d) / (2 * (d + 2)) / (p + p / (h - 1)) =
      (p + p / (h - 1) + d) / (2 * (d + 2)) := by field_simp
  rw [e]
  have e2 : (1 + 2 / h) * (p * (p + d) / (2 * (d + 2))) =
      (p * (p + d) + 2 * p / h * (p + d)) / (2 * (d + 2)) := by field_simp
  rw [e2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have : 0 ≤ p / (h - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ p + d)]

/-- `λ = p h log 3/4` is an admissible exponent when `p ≤ c (γ h)^{-1/2}`, `c ≤ 1/(2 C_reg)`. -/
theorem lifaces_lam_le {Creg γ h p c : ℝ} (hCreg : 1 ≤ Creg) (hγ : 0 < γ) (hh : 0 < h) (hp : 2 ≤ p)
    (hc0 : 0 < c) (hcC : c ≤ 1 / (2 * Creg)) (hpc : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) :
    p * h * (Real.log 3 / 4) ≤ (8 * Creg * γ)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hγh : 0 < γ * h := mul_pos hγ hh
  have hCreg0 : 0 < Creg := by linarith
  have hsq : p ^ 2 * (γ * h) ≤ c ^ 2 := by
    have h1 := mul_self_le_mul_self hp0.le hpc
    have h2 : (γ * h) ^ (-(1 / 2 : ℝ)) * (γ * h) ^ (-(1 / 2 : ℝ)) = (γ * h)⁻¹ := by
      rw [← Real.rpow_add hγh, ← Real.rpow_neg_one]; norm_num
    have h3 : p * p ≤ c ^ 2 * (γ * h)⁻¹ := h1.trans_eq (by rw [← h2]; ring)
    have h4 := mul_le_mul_of_nonneg_right h3 hγh.le
    rw [mul_assoc (c ^ 2), inv_mul_cancel₀ hγh.ne', mul_one] at h4
    linarith
  have hcC' : Creg * c ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcC hCreg0.le
    have e : Creg * (1 / (2 * Creg)) = 1 / 2 := by field_simp
    linarith
  have hc1 : c ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hCreg hc0.le
    linarith
  have h5 : 2 * (p * (γ * h)) ≤ c ^ 2 := by
    have := mul_le_mul_of_nonneg_right hp (mul_nonneg hp0.le hγh.le)
    have e : p * (p * (γ * h)) = p ^ 2 * (γ * h) := by ring
    linarith
  have h6 : Creg * (2 * (p * (γ * h))) ≤ Creg * c ^ 2 :=
    mul_le_mul_of_nonneg_left h5 hCreg0.le
  have h7 : Creg * c ^ 2 ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hCreg0.le hc0.le)
    have e : Creg * c ^ 2 = Creg * c * c := by ring
    linarith
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have h8 : Real.log 3 * (Creg * (2 * (p * (γ * h)))) ≤ 2 * (1 / 2) :=
    mul_le_mul hl3 (h6.trans h7) (by positivity) (by norm_num)
  rw [← one_div, le_div_iff₀ (by positivity)]
  have e : p * h * (Real.log 3 / 4) * (8 * Creg * γ) = Real.log 3 * (Creg * (2 * (p * (γ * h)))) := by
    ring
  linarith

/-- The `r`-th moment of `K₀ 3^{X/4}` when `X` has the exponential moments of the Hölder scale. -/
theorem lifaces_scale_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    {Creg L K₀ r : ℝ}
    (hXe : ∀ lam : ℝ, 0 ≤ lam → lam ≤ L → ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ ≤
      ENNReal.ofReal ((1 + Creg) * Real.exp (lam * (Creg + 2))))
    (hK₀ : 0 ≤ K₀) (hCreg : 0 ≤ Creg) (hr : 1 ≤ r) (hlam : r * (Real.log 3 / 4) ≤ L) :
    ∫⁻ ω, ENNReal.ofReal ((K₀ * (3 : ℝ) ^ (X ω / 4)) ^ r) ∂μ ≤
      ENNReal.ofReal ((K₀ * (1 + Creg) * Real.exp (Real.log 3 / 4 * (Creg + 2))) ^ r) := by
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hr0 : 0 ≤ r := by linarith
  have e : ∀ ω, (K₀ * (3 : ℝ) ^ (X ω / 4)) ^ r =
      K₀ ^ r * Real.exp (r * (Real.log 3 / 4) * X ω) := fun ω ↦ by
    rw [Real.mul_rpow hK₀ (by positivity), ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring_nf
  simp_rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg hK₀ _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hXe _ (mul_nonneg hr0 (by positivity)) hlam) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK₀ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (mul_nonneg hK₀ (by linarith)) (Real.exp_nonneg _),
    Real.mul_rpow hK₀ (by linarith), ← Real.exp_mul, mul_assoc (K₀ ^ r)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (le_of_eq ?_) (Real.exp_nonneg _)
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hK₀ _)
  · exact Real.self_le_rpow_of_one_le (by linarith) hr
  · ring_nf

/-- Collecting the constants of the upper bound: with `G = γ (m-n) log 3`, `K = C_P (1 + C_mol)` and
`C = log (d a C_P) + 2 (2 + 3 K) + 1`. -/
theorem lifaces_upper_exp {d a CP H B γ k p h Cmol Ap Aq : ℝ} (hdaC : 1 ≤ d * a * CP)
    (hCP : 0 ≤ CP) (hCmol : 0 ≤ Cmol) (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hh : 1 ≤ h) (hp : 0 < p)
    (hH0 : 0 ≤ H) (hHG : H ≤ γ * k * Real.log 3) (hB0 : 0 ≤ B)
    (hBG : B ≤ (1 + Cmol) * (γ * k * Real.log 3)) (hAp : 0 ≤ Ap)
    (hrat : p * Aq ≤ (1 + 2 / h) * Ap) :
    (d * (a * (CP * Real.exp (Aq * (H + CP / h * B))))) ^ p ≤
      Real.exp (Ap * γ * k * Real.log 3 +
        (Real.log (d * a * CP) + 2 * (2 + 3 * (CP * (1 + Cmol))) + 1) * p +
        (Real.log (d * a * CP) + 2 * (2 + 3 * (CP * (1 + Cmol))) + 1) / h * Ap * γ * k) := by
  set G := γ * k * Real.log 3 with hG
  set K := CP * (1 + Cmol) with hK
  set C₀ := Real.log (d * a * CP) with hC₀
  have hC₀0 : 0 ≤ C₀ := Real.log_nonneg hdaC
  have hK0 : 0 ≤ K := mul_nonneg hCP (by linarith)
  have hh0 : 0 < h := by linarith
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hG0 : 0 ≤ G := mul_nonneg (mul_nonneg hγ hk) hl30
  have hsum : H + CP / h * B ≤ (1 + K / h) * G := by
    have := mul_le_mul_of_nonneg_left hBG (show 0 ≤ CP / h by positivity)
    have e : CP / h * ((1 + Cmol) * G) = K / h * G := by rw [hK]; ring
    linarith
  have hsum0 : 0 ≤ H + CP / h * B := add_nonneg hH0 (mul_nonneg (by positivity) hB0)
  have hprod : p * (Aq * (H + CP / h * B)) ≤ Ap * G + (2 + 3 * K) / h * (Ap * G) := by
    rw [← mul_assoc]
    refine (mul_le_mul hrat hsum hsum0 (mul_nonneg (by positivity) hAp)).trans ?_
    have h2 : (1 + 2 / h) * (1 + K / h) ≤ 1 + (2 + 3 * K) / h := by
      have h3 : K / h ≤ K := div_le_self hK0 hh
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / h by positivity)
      have e : (1 + 2 / h) * (1 + K / h) = 1 + 2 / h + K / h + 2 / h * (K / h) := by ring
      have e' : 1 + (2 + 3 * K) / h = 1 + 2 / h + K / h + 2 / h * K := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hAp hG0)
    calc _ = (1 + 2 / h) * (1 + K / h) * (Ap * G) := by ring
      _ ≤ (1 + (2 + 3 * K) / h) * (Ap * G) := h5
      _ = _ := by ring
  have hpow : (d * (a * (CP * Real.exp (Aq * (H + CP / h * B))))) ^ p =
      Real.exp (p * C₀ + p * (Aq * (H + CP / h * B))) := by
    have e : d * (a * (CP * Real.exp (Aq * (H + CP / h * B)))) =
        Real.exp (C₀ + Aq * (H + CP / h * B)) := by
      rw [Real.exp_add, hC₀, Real.exp_log (by linarith)]; ring
    rw [e, ← Real.exp_mul]; ring_nf
  rw [hpow]
  refine Real.exp_le_exp.2 ?_
  have h6 : (2 + 3 * K) / h * (Ap * G) ≤
      (C₀ + 2 * (2 + 3 * K) + 1) / h * (Ap * (γ * k)) := by
    have h7 : (2 + 3 * K) * Real.log 3 ≤ C₀ + 2 * (2 + 3 * K) + 1 := by
      have := mul_le_mul_of_nonneg_left hl3 (show 0 ≤ 2 + 3 * K by linarith)
      linarith
    have e : (2 + 3 * K) / h * (Ap * G) =
        (2 + 3 * K) * Real.log 3 / h * (Ap * (γ * k)) := by rw [hG]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h7 hh0.le)
      (mul_nonneg hAp (mul_nonneg hγ hk))
  have h8 : p * C₀ ≤ (C₀ + 2 * (2 + 3 * K) + 1) * p := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have e1 : Ap * γ * k * Real.log 3 = Ap * G := by rw [hG]; ring
  have e2 : (C₀ + 2 * (2 + 3 * K) + 1) / h * Ap * γ * k =
      (C₀ + 2 * (2 + 3 * K) + 1) / h * (Ap * (γ * k)) := by ring
  rw [e1, e2]
  linarith

end LagrangianIntermittency
