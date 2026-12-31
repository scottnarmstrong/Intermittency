module

public import AnomalousScaling.Ext.Increment.PointValues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift averages and logarithms for Theorem 1.5

AZ, `sections/14-increments.tex:281-287`: the passage from the clock `τ` to `log (3^m / r)`, the
integration over the shifts, and the comparison of two cubes.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

/-- The shift cube has volume one. -/
theorem shiftMeasure_univ (d : ℕ) : shiftMeasure d Set.univ = 1 := by
  rw [shiftMeasure, comap_subtype_coe_apply (measurableSet_cube _ _) volume Set.univ,
    Set.image_univ, Subtype.range_coe, ← ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne,
    ← ENNReal.ofReal_one]
  congr 1
  change volume.real (cube (0 : Vec d) 0) = 1
  rw [cube, TwoLevel.azDipole_cube_eq_ball]
  exact (TwoLevel.azDipole_volume_real_ball 0 (by positivity)).trans (by simp)

/-- Uniform logarithmic bounds pass to the integral over a probability space. -/
theorem abs_log_lintegral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = 1) {f : α → ℝ≥0∞} {T B : ℝ}
    (hf : ∀ᵐ x ∂μ, 0 < f x ∧ f x < ⊤ ∧ |Real.log (f x).toReal - T| ≤ B) :
    0 < ∫⁻ x, f x ∂μ ∧ ∫⁻ x, f x ∂μ < ⊤ ∧ |Real.log (∫⁻ x, f x ∂μ).toReal - T| ≤ B := by
  have hlo : ENNReal.ofReal (Real.exp (T - B)) ≤ ∫⁻ x, f x ∂μ := by
    have H := lintegral_mono_ae (μ := μ) (f := fun _ ↦ ENNReal.ofReal (Real.exp (T - B)))
      (g := f) (hf.mono fun x hx ↦ by
        rw [ENNReal.ofReal_le_iff_le_toReal hx.2.1.ne,
          ← Real.le_log_iff_exp_le (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne)]
        linarith only [(abs_le.mp hx.2.2).1])
    rwa [lintegral_const, hμ, mul_one] at H
  have hhi : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal (Real.exp (T + B)) := by
    have H := lintegral_mono_ae (μ := μ) (f := f)
      (g := fun _ ↦ ENNReal.ofReal (Real.exp (T + B))) (hf.mono fun x hx ↦ by
        rw [← ENNReal.ofReal_toReal hx.2.1.ne]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne)]
        linarith only [(abs_le.mp hx.2.2).2])
    rwa [lintegral_const, hμ, mul_one] at H
  have hpos := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hlo
  have hfin := hhi.trans_lt ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨hpos, hfin, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := (Real.le_log_iff_exp_le hreal).mpr ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hlo)
    linarith only [this]
  · have := (Real.log_le_iff_le_exp hreal).mpr
      (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hhi)
    linarith only [this]

private theorem log_three_bounds : 1 ≤ Real.log 3 ∧ Real.log 3 ≤ 2 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  · exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

private theorem order_sq_mul_le {p γ : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hpγ : p * Real.sqrt γ ≤ 1) :
    p ^ 2 * γ ≤ p * Real.sqrt γ := by
  have H := mul_le_mul_of_nonneg_left hpγ (mul_nonneg hp (Real.sqrt_nonneg γ))
  calc
    _ = (p * Real.sqrt γ) * (p * Real.sqrt γ) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hγ, sq]
    _ ≤ _ := by simpa only [mul_one] using H

/-- The clock is replaced by `(log 3) γ g`, and the exponent `ℓ = log (3^m / r)` differs from
`g log 3` by at most `4 log 3`. Here `P` is `2 (d + 2)`. -/
theorem increment_clock_to_log {L A τ ρ p γ h g ℓ E Cmol P : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hpγ : p * Real.sqrt γ ≤ 1) (hh : 0 < h) (hE : 0 ≤ E) (hCmol : 0 ≤ Cmol) (hP : 0 ≤ P)
    (hA : 0 ≤ A) (hAp : A ≤ p ^ 2 / 4) (hpA : p ^ 2 ≤ P * A) (hg : 0 ≤ g)
    (hℓ : g * Real.log 3 ≤ ℓ ∧ ℓ ≤ g * Real.log 3 + 4 * Real.log 3)
    (hτ : 0 ≤ Real.log 3 * γ * g - τ ∧ Real.log 3 * γ * g - τ ≤ ρ * (Real.log 3 * γ * g))
    (hρ : ρ ≤ Cmol / h) (hL : |L - A * τ| ≤ E * p * Real.sqrt γ + E / h * p ^ 2 * γ * g) :
    |L - A * γ * ℓ| ≤ (E + 2 + P * E + Cmol) * p * Real.sqrt γ +
      (E + 2 + P * E + Cmol) / h * A * γ * ℓ := by
  obtain ⟨hlog, hlog2⟩ := log_three_bounds
  have hgℓ : g ≤ ℓ := (le_mul_of_one_le_right hg hlog).trans hℓ.1
  have hℓ₀ : 0 ≤ ℓ := hg.trans hgℓ
  have hsq := order_sq_mul_le hγ hp hpγ
  have hs₀ : 0 ≤ p * Real.sqrt γ := by positivity
  have h₁ : E / h * p ^ 2 * γ * g ≤ P * E / h * A * γ * ℓ := calc
    _ ≤ E / h * (P * A) * γ * ℓ := by gcongr
    _ = _ := by ring
  have h₂ : A * (Real.log 3 * γ * g - τ) ≤ Cmol / h * A * γ * ℓ := calc
    _ ≤ A * (Cmol / h * (Real.log 3 * γ * g)) := by
      refine mul_le_mul_of_nonneg_left (hτ.2.trans ?_) hA
      exact mul_le_mul_of_nonneg_right hρ (by positivity)
    _ = Cmol / h * A * γ * (g * Real.log 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hℓ.1 (by positivity)
  have h₃ : A * γ * (ℓ - g * Real.log 3) ≤ 2 * (p * Real.sqrt γ) := calc
    _ ≤ p ^ 2 / 4 * γ * (4 * 2) := by
      refine mul_le_mul (by gcongr) (by linarith only [hℓ.2, hlog2])
        (by linarith only [hℓ.1]) (by positivity)
    _ = 2 * (p ^ 2 * γ) := by ring
    _ ≤ _ := by linarith only [hsq]
  have h₂₀ := mul_nonneg hA hτ.1
  have h₃₀ : 0 ≤ A * γ * (ℓ - g * Real.log 3) :=
    mul_nonneg (by positivity) (by linarith only [hℓ.1])
  have e₁ : 0 ≤ (P * E + Cmol) * (p * Real.sqrt γ) := by positivity
  have e₂ : 0 ≤ (E + 2) / h * A * γ * ℓ := by positivity
  have hid : L - A * γ * ℓ = (L - A * τ) - A * (Real.log 3 * γ * g - τ) -
      A * γ * (ℓ - g * Real.log 3) := by ring
  have hsum : (E + 2 + P * E + Cmol) * p * Real.sqrt γ +
      (E + 2 + P * E + Cmol) / h * A * γ * ℓ =
      (E + 2) * (p * Real.sqrt γ) + (P * E + Cmol) * (p * Real.sqrt γ) +
        (E + 2) / h * A * γ * ℓ + P * E / h * A * γ * ℓ + Cmol / h * A * γ * ℓ := by ring
  have hE' : E * p * Real.sqrt γ = E * (p * Real.sqrt γ) := by ring
  rw [hid, hsum]
  rw [hE'] at hL
  obtain ⟨hL₁, hL₂⟩ := abs_le.mp hL
  rw [abs_le]
  constructor <;> linarith only [hL₁, hL₂, h₁, h₂, h₃, h₂₀, h₃₀, e₁, e₂, hs₀]

/-- The comparison of two cubes at the same separation: the bound at `ℓ` and at `ℓ₀ ≤ 6 log 3`
gives the bound for the difference with the constant multiplied by `2 + 3 log 3`. -/
theorem increment_log_sub_of_two {L L₀ A p γ h ℓ ℓ₀ C : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hpγ : p * Real.sqrt γ ≤ 1) (hh : 1 ≤ h) (hC : 0 ≤ C) (hA : 0 ≤ A) (hAp : A ≤ p ^ 2 / 4)
    (hℓ : ℓ₀ ≤ ℓ) (hℓ₀ : 0 ≤ ℓ₀ ∧ ℓ₀ ≤ 6 * Real.log 3)
    (h₁ : |L - A * γ * ℓ| ≤ C * p * Real.sqrt γ + C / h * A * γ * ℓ)
    (h₀ : |L₀ - A * γ * ℓ₀| ≤ C * p * Real.sqrt γ + C / h * A * γ * ℓ₀) :
    |L - L₀ - A * γ * (ℓ - ℓ₀)| ≤ (2 + 3 * Real.log 3) * C * p * Real.sqrt γ +
      (2 + 3 * Real.log 3) * C / h * A * γ * (ℓ - ℓ₀) := by
  have hlog := log_three_bounds.1
  have hsq := order_sq_mul_le hγ hp hpγ
  have hdiv : C / h ≤ C := div_le_self hC hh
  have hextra : 2 * (C / h * A * γ * ℓ₀) ≤ 3 * Real.log 3 * C * p * Real.sqrt γ := calc
    _ ≤ 2 * (C * (p ^ 2 / 4) * γ * (6 * Real.log 3)) := by
      have := hℓ₀.1
      gcongr
      exact hℓ₀.2
    _ = 3 * Real.log 3 * C * (p ^ 2 * γ) := by ring
    _ ≤ 3 * Real.log 3 * C * (p * Real.sqrt γ) := by gcongr
    _ = _ := by ring
  have hgrow : C / h * A * γ * (ℓ - ℓ₀) ≤
      (2 + 3 * Real.log 3) * C / h * A * γ * (ℓ - ℓ₀) := by
    have hnn : 0 ≤ C / h * A * γ * (ℓ - ℓ₀) :=
      mul_nonneg (by positivity) (by linarith only [hℓ])
    calc
      _ ≤ (2 + 3 * Real.log 3) * (C / h * A * γ * (ℓ - ℓ₀)) :=
        le_mul_of_one_le_left hnn (by linarith only [hlog])
      _ = _ := by ring
  rw [show L - L₀ - A * γ * (ℓ - ℓ₀) = (L - A * γ * ℓ) - (L₀ - A * γ * ℓ₀) by ring]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₀).trans ?_)
  linarith only [hextra, hgrow]

end AnomalousScaling
