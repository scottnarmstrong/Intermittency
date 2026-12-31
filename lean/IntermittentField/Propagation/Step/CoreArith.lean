module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The one-step estimate: the arithmetic of the last line of Proposition 4.5 (`04:105`–`04:141`)

Split off from `Core.lean`: the constant `pgstepQ`, the elementary inequality `pgstep_core_arith` and the bound
`pgstep_psi_le` on a weighted mean of integrals. -/

public section

open MeasureTheory

namespace IntermittentField

variable {d N r : ℕ}

/-- The constant of the final bound of `pgstep_assemble_ae`. -/
noncomputable def pgstepQ (d : ℕ) (Cm : ℝ) : ℝ :=
  Cm + 16 / 9 * Cm + 2 * Cm * (Cm + 1) + 16 / 9 + 2 * Cm + 1280 * (16 / 9) * d ^ 2 * Cm +
    16 / 9 * d ^ 4 * Cm + 64 * d * Cm ^ 2 * (2 * Cm + 1) + 96 * d ^ 2 * Cm ^ 2 * (2 * Cm + 1) + 8 * Cm +
    16 / 9 * Cm

/-- The arithmetic of the last line of Proposition 4.5: with `σ = √γ`, `ρ = γ`, `K S_{L'} ≥ 9/16`,
`√γ h⁵ ≤ 1`, every term of the bound of `pgstep_assemble_ae` is at most `C K B γ (S_L + S_{L'})`. -/
theorem pgstep_core_arith (hd : 1 ≤ d) (hN : N = 1 ∨ N = 2) {Cm K B γ h δ S S' : ℝ}
    (hCm : 0 ≤ Cm) (hK : 1 ≤ K) (hB : 0 ≤ B) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 1 ≤ h)
    (hqh : Real.sqrt γ * h ^ 5 ≤ 1) (hS : 0 ≤ S) (hS' : 0 ≤ S') (hKS : 9 / 16 ≤ K * S')
    (hδ : |δ| ≤ Cm * Real.sqrt γ) :
    B * (1 / 2 * (N * (Cm * K * γ * (S + S'))) + |δ| * Real.sqrt γ +
        (|δ| / Real.sqrt γ + 1) * (N * (Cm * K * γ * S')) + γ + γ⁻¹ * (N * (Cm * K * γ ^ 2 * S')) +
        (80 * N ^ 4 * (Real.sqrt d ^ 4 * (Cm * (γ * h) ^ 2)) + N * d ^ 4 / 2 * (Cm * γ))) +
      |δ| * (16 * N ^ 2 * (Real.sqrt d ^ 2 * (Cm * γ * h)) * (B * Real.sqrt (N * (Cm * K * S')))) +
      2 * (12 * N ^ 2 * (Real.sqrt d ^ 2 * (Cm * γ * h)) *
        (B * (Real.sqrt d * (Cm * γ * h ^ 4) * Real.sqrt (N * (Cm * K * S'))))) +
      2 * (N * (Cm * K * γ * (2 * B) * S')) + Cm * γ * B ≤ pgstepQ d Cm * (K * B * γ * (S + S')) := by
  have hN2 : (N : ℝ) ≤ 2 := by rcases hN with rfl | rfl <;> norm_num
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set q := Real.sqrt γ with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hγ
  have hq2 : q ^ 2 = γ := Real.sq_sqrt hγ.le
  have hq1 : q ≤ 1 := by nlinarith
  have hqh1 : q * h ≤ 1 := by
    have : h ≤ h ^ 5 := le_self_pow₀ hh (by norm_num)
    nlinarith
  have hs0 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsd : Real.sqrt d ≤ d := by
    have := Real.sqrt_nonneg (d : ℝ)
    nlinarith
  have hd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set Y := K * S' with hY
  set P := K * B * γ * (S + S') with hP
  have hK0 : 0 ≤ K := by linarith
  have hYT : Y ≤ K * (S + S') := mul_le_mul_of_nonneg_left (by linarith) hK0
  have hP0 : 0 ≤ P := by positivity
  have hBγ : B * γ ≤ 16 / 9 * P := by
    have : B * γ * (9 / 16) ≤ P := by
      calc B * γ * (9 / 16) ≤ B * γ * (K * (S + S')) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = P := by rw [hP]; ring
    linarith
  have hBγY : B * γ * Y ≤ P :=
    calc B * γ * Y ≤ B * γ * (K * (S + S')) := mul_le_mul_of_nonneg_left hYT (by positivity)
      _ = P := by rw [hP]; ring
  have hγh2 : γ * h ^ 2 ≤ 1 := by
    have : (q * h) ^ 2 ≤ 1 := by nlinarith only [hqh1, mul_nonneg hq0.le (by linarith : (0 : ℝ) ≤ h)]
    calc γ * h ^ 2 = (q * h) ^ 2 := by rw [mul_pow, hq2]
      _ ≤ 1 := this
  have hγh5 : γ * h ^ 5 ≤ 1 :=
    calc γ * h ^ 5 = q * (q * h ^ 5) := by rw [← hq2]; ring
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hqh hq0.le
      _ ≤ 1 := by linarith
  have hS1' : Real.sqrt (N * (Cm * K * S')) ≤ (2 * Cm + 1) * Y := by
    have hY0 : 0 ≤ Y := by linarith
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have e : (N : ℝ) * (Cm * K * S') = N * Cm * Y := by rw [hY]; ring
    rw [e]
    calc (N : ℝ) * Cm * Y ≤ 2 * Cm * Y := by gcongr
      _ ≤ (2 * Cm + 1) ^ 2 * (9 / 16) * Y := by
          refine mul_le_mul_of_nonneg_right ?_ hY0
          nlinarith only [sq_nonneg Cm, hCm]
      _ ≤ (2 * Cm + 1) ^ 2 * Y * Y := by
          rw [mul_assoc _ (9 / 16 : ℝ) Y, mul_assoc _ Y Y]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKS (by linarith)) (by positivity)
      _ = _ := by ring
  -- the individual terms
  have t1 : B * (1 / 2 * (N * (Cm * K * γ * (S + S')))) ≤ Cm * P := by
    have hX0 : 0 ≤ Cm * K * γ * (S + S') := by positivity
    have h2 : 1 / 2 * ((N : ℝ) * (Cm * K * γ * (S + S'))) ≤ Cm * K * γ * (S + S') := by
      have := mul_nonneg (sub_nonneg.2 hN2) hX0
      linarith
    calc B * (1 / 2 * (N * (Cm * K * γ * (S + S')))) ≤ B * (Cm * K * γ * (S + S')) :=
          mul_le_mul_of_nonneg_left h2 hB
      _ = Cm * P := by rw [hP]; ring
  have t2 : B * (|δ| * q) ≤ 16 / 9 * Cm * P := by
    calc B * (|δ| * q) ≤ B * (Cm * q * q) := by gcongr
      _ = Cm * (B * γ) := by rw [← hq2]; ring
      _ ≤ Cm * (16 / 9 * P) := by gcongr
      _ = _ := by ring
  have t3 : B * ((|δ| / q + 1) * (N * (Cm * K * γ * S'))) ≤ 2 * Cm * (Cm + 1) * P := by
    have h1 : |δ| / q ≤ Cm := (div_le_iff₀ hq0).2 hδ
    have hX0 : 0 ≤ Cm * K * γ * S' := by positivity
    calc B * ((|δ| / q + 1) * (N * (Cm * K * γ * S'))) ≤ B * ((Cm + 1) * (2 * (Cm * K * γ * S'))) := by
          gcongr
      _ = 2 * Cm * (Cm + 1) * (B * γ * Y) := by rw [hY]; ring
      _ ≤ _ := by gcongr
  have t5 : B * (γ⁻¹ * (N * (Cm * K * γ ^ 2 * S'))) ≤ 2 * Cm * P := by
    have hX0 : 0 ≤ Cm * K * γ ^ 2 * S' := by positivity
    calc B * (γ⁻¹ * (N * (Cm * K * γ ^ 2 * S'))) ≤ B * (γ⁻¹ * (2 * (Cm * K * γ ^ 2 * S'))) := by
          gcongr
      _ = 2 * Cm * (B * γ * Y) := by rw [hY]; field_simp
      _ ≤ _ := by gcongr
  have hN4 : (N : ℝ) ^ 4 ≤ 16 := by
    calc (N : ℝ) ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hN22 : (N : ℝ) ^ 2 ≤ 4 := by
    calc (N : ℝ) ^ 2 ≤ 2 ^ 2 := by gcongr
      _ = 4 := by norm_num
  have t6 : B * (80 * N ^ 4 * (Real.sqrt d ^ 4 * (Cm * (γ * h) ^ 2))) ≤ 1280 * (16 / 9) * d ^ 2 * Cm * P := by
    have : Real.sqrt d ^ 4 = (d : ℝ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs0]
    have hγγ : γ ^ 2 * h ^ 2 ≤ γ * 1 :=
      calc γ ^ 2 * h ^ 2 = γ * (γ * h ^ 2) := by ring
        _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hγh2 hγ.le
    calc B * (80 * N ^ 4 * (Real.sqrt d ^ 4 * (Cm * (γ * h) ^ 2)))
        = B * (80 * N ^ 4 * (d ^ 2 * (Cm * (γ ^ 2 * h ^ 2)))) := by rw [this]; ring
      _ ≤ B * (80 * 16 * (d ^ 2 * (Cm * (γ * 1)))) := by gcongr
      _ = 1280 * d ^ 2 * Cm * (B * γ) := by ring
      _ ≤ 1280 * d ^ 2 * Cm * (16 / 9 * P) := by gcongr
      _ = _ := by ring
  have t7 : B * (N * d ^ 4 / 2 * (Cm * γ)) ≤ 16 / 9 * d ^ 4 * Cm * P := by
    calc B * (N * d ^ 4 / 2 * (Cm * γ)) ≤ B * (2 * d ^ 4 / 2 * (Cm * γ)) := by gcongr
      _ = d ^ 4 * Cm * (B * γ) := by ring
      _ ≤ d ^ 4 * Cm * (16 / 9 * P) := by gcongr
      _ = _ := by ring
  have hc2 : Real.sqrt d ^ 2 * (Cm * γ * h) = d * (Cm * γ * h) := by rw [hs0]
  have t8 : |δ| * (16 * N ^ 2 * (Real.sqrt d ^ 2 * (Cm * γ * h)) * (B * Real.sqrt (N * (Cm * K * S')))) ≤
      64 * d * Cm ^ 2 * (2 * Cm + 1) * P := by
    rw [hc2]
    calc |δ| * (16 * N ^ 2 * (d * (Cm * γ * h)) * (B * Real.sqrt (N * (Cm * K * S'))))
        ≤ (Cm * q) * (16 * 4 * (d * (Cm * γ * h)) * (B * ((2 * Cm + 1) * Y))) := by gcongr
      _ = 64 * d * Cm ^ 2 * (2 * Cm + 1) * ((q * h) * (B * γ * Y)) := by ring
      _ ≤ 64 * d * Cm ^ 2 * (2 * Cm + 1) * (1 * P) := by gcongr
      _ = _ := by ring
  have t9 : 2 * (12 * N ^ 2 * (Real.sqrt d ^ 2 * (Cm * γ * h)) *
      (B * (Real.sqrt d * (Cm * γ * h ^ 4) * Real.sqrt (N * (Cm * K * S'))))) ≤
      96 * d ^ 2 * Cm ^ 2 * (2 * Cm + 1) * P := by
    rw [hc2]
    have hq5 : γ * h ^ 5 * (B * γ * Y) ≤ 1 * P := by gcongr
    calc 2 * (12 * N ^ 2 * (d * (Cm * γ * h)) * (B * (Real.sqrt d * (Cm * γ * h ^ 4) *
          Real.sqrt (N * (Cm * K * S'))))) ≤
        2 * (12 * 4 * (d * (Cm * γ * h)) * (B * (d * (Cm * γ * h ^ 4) * ((2 * Cm + 1) * Y)))) := by
          gcongr
      _ = 96 * d ^ 2 * Cm ^ 2 * (2 * Cm + 1) * (γ * h ^ 5 * (B * γ * Y)) := by ring
      _ ≤ _ := by rw [one_mul] at hq5; gcongr
  have t10 : 2 * (N * (Cm * K * γ * (2 * B) * S')) ≤ 8 * Cm * P := by
    calc 2 * (N * (Cm * K * γ * (2 * B) * S')) ≤ 2 * (2 * (Cm * K * γ * (2 * B) * S')) := by
          gcongr
      _ = 8 * Cm * (B * γ * Y) := by rw [hY]; ring
      _ ≤ _ := by gcongr
  have t11 : Cm * γ * B ≤ 16 / 9 * Cm * P := by
    calc Cm * γ * B = Cm * (B * γ) := by ring
      _ ≤ Cm * (16 / 9 * P) := by gcongr
      _ = _ := by ring
  have t4 : B * γ ≤ 16 / 9 * P := hBγ
  have e : B * (1 / 2 * (N * (Cm * K * γ * (S + S'))) + |δ| * q + (|δ| / q + 1) * (N * (Cm * K * γ * S')) + γ +
      γ⁻¹ * (N * (Cm * K * γ ^ 2 * S')) + (80 * N ^ 4 * (Real.sqrt d ^ 4 * (Cm * (γ * h) ^ 2)) +
        N * d ^ 4 / 2 * (Cm * γ))) =
      B * (1 / 2 * (N * (Cm * K * γ * (S + S')))) + B * (|δ| * q) + B * ((|δ| / q + 1) * (N * (Cm * K * γ * S'))) +
      B * γ + B * (γ⁻¹ * (N * (Cm * K * γ ^ 2 * S'))) + B * (80 * N ^ 4 * (Real.sqrt d ^ 4 * (Cm * (γ * h) ^ 2))) +
      B * (N * d ^ 4 / 2 * (Cm * γ)) := by ring
  rw [e]
  have hd2 : (d : ℝ) ≤ d ^ 2 := by nlinarith only [hd1]
  have hdd : 64 * d * Cm ^ 2 * (2 * Cm + 1) ≤ 64 * d * Cm ^ 2 * (2 * Cm + 1) := le_rfl
  unfold pgstepQ
  nlinarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, hP0]

/-- `|Ψ| ≤ B` for the weighted mean of `∫ g_t` with `|g_t| ≤ B`. -/
theorem pgstep_psi_le {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∑ t, c t = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Z → Ω → ℝ} {B : ℝ}
    (hg : ∀ t ω, |g t ω| ≤ B) : |∑ t, c t * ∫ ω, g t ω ∂μ| ≤ B :=
  calc |∑ t, c t * ∫ ω, g t ω ∂μ| ≤ ∑ t, |c t * ∫ ω, g t ω ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, c t * B := Finset.sum_le_sum fun t _ ↦ by
        rw [abs_mul, abs_of_nonneg (hc0 t)]
        have h1 : ‖∫ ω, g t ω ∂μ‖ ≤ B * μ.real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hg t ω))
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_left h1 (hc0 t)
    _ = B := by rw [← Finset.sum_mul, hc1, one_mul]

end IntermittentField
