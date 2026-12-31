module

public import SpontaneousStochasticity.Interfaces.Iterate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The diffusivity-weighted pairing moment from the block iterate -/

public section

namespace SpontaneousStochasticity.Bilinear

open Interfaces MeasureTheory
open scoped ENNReal

private theorem diffusivity_power {ν s κ : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    s * (ν / s) ^ κ = ν ^ κ * s ^ (1 - κ) := by
  rw [Real.div_rpow hν.le hs.le, Real.rpow_sub hs, Real.rpow_one]
  ring

/-- The iterate controls the diffusivity-weighted local pairing moment
at the exponent strictly below one used in sections/06-rate.tex:394.
The hypothesis supplies `e.rate.iterate`. -/
theorem bilinear_diffusivity_pairing_decay_cond (h_iterate : Iterate.rateIterateStmt)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
      ∃ κ₁ C gamma0 : ℝ, 0 < κ₁ ∧ κ₁ < 1 ∧ 0 < C ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
        ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (m : ℤ) (ν : Set.Ioi (0 : ℝ)),
            let s := (effectiveDiffusivity P hP m ν : ℝ)
            ENNReal.ofReal s * Pairing.localPairingFourthMoment hP Creg m ν ≤
              ENNReal.ofReal (C * (Real.sqrt γ)⁻¹ * (ν : ℝ) ^ κ₁ * s ^ (1 - κ₁)) := by
  intro Creg hCreg
  obtain ⟨cb, C, gamma0, hcb, hcb₁, hC, hγ₀, hγ₀cap, hκ, hκ₁, h⟩ :=
    h_iterate d cstar hcstar hd Creg hCreg
  let κ₁ := cb / Real.log 3
  refine ⟨κ₁, C / cb, gamma0, hκ, hκ₁, div_pos hC hcb, hγ₀, hγ₀cap, ?_⟩
  intro γ hγ hsmall P hP m ν s
  obtain ⟨l, w, htuple, hbounds⟩ := h γ hγ hsmall
  obtain ⟨hb, hq, hlast⟩ := hbounds P hP ν m
  have hw : cb * Real.sqrt γ ≤ w := htuple.2.2.1
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  let ρ := Pairing.localPairingFourthMoment hP Creg m ν
  have hρ : ENNReal.ofReal (cb * Real.sqrt γ) * ρ ≤
      ENNReal.ofReal (C * ((ν : ℝ) / s) ^ κ₁) := calc
    _ ≤ ENNReal.ofReal w * ρ :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _
    _ ≤ ENNReal.ofReal (Contract.cutoffSensitivity P hP m ν) + ENNReal.ofReal w * ρ :=
      le_add_left le_rfl
    _ ≤ _ := hb.trans (ENNReal.ofReal_le_ofReal (hq.trans hlast))
  have hγsqrt := Real.sqrt_pos.2 hγ
  have hp : 0 < cb * Real.sqrt γ := mul_pos hcb hγsqrt
  have hfac : 0 ≤ s / (cb * Real.sqrt γ) := div_nonneg hs.le hp.le
  have hmul := mul_le_mul_right hρ (ENNReal.ofReal (s / (cb * Real.sqrt γ)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hfac,
    div_mul_cancel₀ _ hp.ne', ← ENNReal.ofReal_mul hfac] at hmul
  refine hmul.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [show (s / (cb * Real.sqrt γ)) * (C * ((ν : ℝ) / s) ^ κ₁) =
      C / cb * (Real.sqrt γ)⁻¹ * (s * ((ν : ℝ) / s) ^ κ₁) by
    rw [div_eq_mul_inv s, mul_inv, div_eq_mul_inv C]
    ring, diffusivity_power ν.property hs]
  ring

end SpontaneousStochasticity.Bilinear
