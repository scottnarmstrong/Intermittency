module

public import LagrangianIntermittency.Floor.Exponents.Max
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
public import AnomalousScaling.Frozen.Defs.growthExponent
import LagrangianIntermittency.Floor.Exponents.Lower
import LagrangianIntermittency.Floor.Exponents.Scale

/-! # Theorem 3.15(a) (`sections/06-floor.tex:51-61`)

With `α₀ = 1 - C_reg √γ`, Borel–Cantelli gives `Z_m(α₀)/m → 0` almost surely; on that event and on the
event of (e.floor.max), `s(n; ξ) ≥ α₀` for all unit `ξ` and all `n`, hence `ζ_p ≥ α₀ p` by
(e.floor.count). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The tail at `α₀ = 1 - C_reg √γ` in the form `c e^{-aN}`. -/
private theorem lifloor_tail_form {Creg γ : ℝ} (hC : 1 ≤ Creg) (hγ : 0 < γ) (N : ℕ) :
    Creg * Real.exp (-((1 - (1 - Creg * Real.sqrt γ)) ^ 2 * ((N : ℝ) - Creg)) / (Creg * γ)) =
      Creg * Real.exp (Creg ^ 2) * Real.exp (-(Creg * N)) := by
  have h0 : 0 < Creg := zero_lt_one.trans_le hC
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  have : (1 - (1 - Creg * Real.sqrt γ)) ^ 2 = Creg ^ 2 * γ := by
    rw [sub_sub_cancel, mul_pow, Real.sq_sqrt hγ.le]
  rw [this]
  field_simp
  ring

/-- **The floor `s(n; ξ) ≥ α₀`** and the bound `ζ_p ≥ α₀ p` of Theorem 3.15(a). -/
theorem lifloor_quenched (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n : ℤ, ∀ p : ℝ, 0 < p →
      (((1 - Creg * Real.sqrt γ) * p : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω ∧
      (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d < p →
        ((p - γ * growthExponent d p : ℝ) : EReal) < quenchedExponent M p n ξ ω) := by
  obtain ⟨Creg, γSS, hC, hγS, hγ32, hcap, H⟩ := lifloor_holder d cstar hc
  refine ⟨Creg, γSS, hC, hγS, hγ32, fun γ hγ hγγ M hM ↦ ?_⟩
  have hC0 : 0 < Creg := zero_lt_one.trans_le hC
  have hcap' : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγγ) hC0.le).trans hcap
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hα0 : 0 < 1 - Creg * Real.sqrt γ := by linarith
  choose Z hZm hZt hZmax using fun m : ℤ ↦ H γ hγγ M hM m _ hα0 le_rfl
  have hsc := lifloor_scale_ae_le M.P.toMeasure Z (c := Creg * Real.exp (Creg ^ 2)) (a := Creg)
    (by positivity) hC0 fun m N ↦ by
      rw [← lifloor_tail_form hC hγ N]; exact hZt m N
  filter_upwards [hsc, ae_all_iff.2 hZmax] with ω hsc hmx ξ hξ n p hp
  have hs : ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ lifaceGradExp M n ξ ω := by
    have hd0 : (0 : ℝ) < d / 2 * Creg := by
      have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
      positivity
    refine lifloor_le_liminf n (fun m ↦ ENNReal.ofReal (lifaceGradMax M m n ξ ω))
      (fun m ↦ Real.log (d / 2 * Creg) + (Creg * Real.sqrt γ * Real.log 3 / 2) * Z m ω) ?_ ?_
    · filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      have hb := hmx m ξ n hm
      rw [sub_sub_cancel, hξ, mul_one] at hb
      refine (lifloor_log_le hd0 (ENNReal.ofReal_le_ofReal hb)).trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    · intro ε hε
      exact lifloor_error_le _ _ (by positivity) n (fun m ↦ (Z m ω : ℝ)) hsc ε hε
  have h1 : (((1 - Creg * Real.sqrt γ) * p : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω := by
    refine le_trans ?_ (liface_count M hp n ξ ω).1
    rw [mul_comm, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hs (EReal.coe_nonneg.2 hp.le)
  refine ⟨h1, fun hp2 ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h1⟩
  have hγ12 : γ ^ (-(1 / 2 : ℝ)) = (Real.sqrt γ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hγ.le]
  rw [hγ12] at hp2
  have hD : (0 : ℝ) < 2 * ((d : ℝ) + 2) := by positivity
  have key : 2 * ((d : ℝ) + 2) * Creg < Real.sqrt γ * (p + d) := by
    have h3 : 2 * ((d : ℝ) + 2) * Creg * (Real.sqrt γ)⁻¹ < p + d := by linarith
    rw [← div_eq_mul_inv, div_lt_iff₀ hsq] at h3
    linarith [mul_comm (p + d) (Real.sqrt γ)]
  rw [← sub_pos, growthExponent]
  have e : (1 - Creg * Real.sqrt γ) * p - (p - γ * (p * (p + d) / (2 * ((d : ℝ) + 2)))) =
      p * Real.sqrt γ * (Real.sqrt γ * (p + d) - 2 * ((d : ℝ) + 2) * Creg) / (2 * ((d : ℝ) + 2)) := by
    rw [show γ = Real.sqrt γ ^ 2 from (Real.sq_sqrt hγ.le).symm]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    ring
  rw [e]
  exact div_pos (mul_pos (mul_pos hp hsq) (by linarith)) hD

end LagrangianIntermittency
