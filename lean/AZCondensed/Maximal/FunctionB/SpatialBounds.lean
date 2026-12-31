module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.FunctionB.Absorption
import AZCondensed.Maximal.FunctionB.History
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The finite ladder maximum and its weighted consequence. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

/-- Proposition 6.3 (absorption). The expected pair bound at a maximizing index bounds the entire
finite ladder maximum in terms of the observation moments. -/
theorem maximal_ladder_le_observation_moments_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ K γ₀ : ℝ, 1 ≤ K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ p →
    p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (g₀ : ℤ) (k : ℕ),
    let h := blockLength γ
    let g := ladderScale g₀ h
    let R := maximalAverage M n e' obs p
    let S := fun a ↦ observationMoment M n e' obs p (g a) 0
    let μ := M.P.toMeasure.completion
    let M₀ := ⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))
    let A := max 1 M₀
    let B := max 1 (⨆ a : Fin (k + 1), (S a) ^ (1 / p))
    A < ⊤ ∧ (1 < A → ∃ b : Fin (k + 1),
      A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) →
    (∀ b : Fin (k + 1), 1 < A →
      A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) →
      A ^ (2 * p) ≤ ENNReal.ofReal (C ^ p) * A ^ p *
        (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) ^ p *
        (∑ a ∈ Finset.range (b : ℕ), ENNReal.ofReal ((3 : ℝ) ^
          (-(d : ℝ) * (((b : ℕ) : ℝ) - a - 1) * (h : ℝ) +
            C * p * Real.sqrt γ * (((b : ℕ) : ℝ) - a) * (h : ℝ)))) +
        ENNReal.ofReal (C ^ p * (3 : ℝ) ^
          (-(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * (((b : ℕ) : ℝ) + 1) * (h : ℝ)))) →
    A ≤ ENNReal.ofReal K * B ∧ M₀ ≤ ENNReal.ofReal K * B := by
  obtain ⟨K, γ₀, hK, hγ₀, hγ₄, H⟩ := ladder_absorption_of_inputs d hd C hC
  refine ⟨K, γ₀, hK, hγ₀, hγ₄, ?_⟩
  intro γ p hγ hsmall hp hpr M n e' obs g₀ k h g R S μ M₀ A B hfin hsum
  suffices hh : A ≤ ENNReal.ofReal K * B from ⟨hh, (le_max_right _ _).trans hh⟩
  have hK' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK
  by_cases ha : 1 < A
  · by_cases hb : B = ⊤
    · rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
      exact le_top
    obtain ⟨b, hb'⟩ := hfin.2 ha
    have Hsum := hsum b ha hb'
    have hA' : 1 ≤ A.toReal :=
      by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hfin.1.ne ha.le
    have hB' : 1 ≤ B.toReal :=
      by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hb (le_max_left 1 _)
    let w (a : ℕ) : ℝ := (3 : ℝ) ^
      (-(d : ℝ) * (((b : ℕ) : ℝ) - a - 1) * (h : ℝ) +
        C * p * Real.sqrt γ * (((b : ℕ) : ℝ) - a) * (h : ℝ))
    let E := B.toReal + (3 : ℝ) ^ (-(h : ℝ) / 4) * A.toReal
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hp₀ : 0 ≤ p := by linarith
    have hB₀ : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hA₀ : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    change A ^ (2 * p) ≤ ENNReal.ofReal (C ^ p) * A ^ p *
      (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) ^ p *
      (∑ a ∈ Finset.range b.val, ENNReal.ofReal (w a)) + _ at Hsum
    rw [← ENNReal.ofReal_toReal hfin.1.ne, ← ENNReal.ofReal_toReal hb,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hB₀ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hA₀ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hA₀ hp₀,
      ENNReal.ofReal_rpow_of_nonneg hE hp₀,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by dsimp [w]; positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at Hsum
    have hscalar := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 Hsum
    have hbound := H γ p hγ hsmall hp hpr b.val A.toReal B.toReal hA' hB' hscalar
    rw [← ENNReal.ofReal_toReal hfin.1.ne, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound
  · have hb1 : (1 : ℝ≥0∞) ≤ B := le_max_left _ _
    exact (le_of_not_gt ha).trans (by simpa only [one_mul] using (mul_le_mul' hK' hb1))

/-- Proposition 6.3 (weighted). Cauchy–Schwarz bounds the weighted observation, and translation
invariance and the history condition bound the translated moment. -/
theorem weighted_maximalAverage_le_of_inputs {d : ℕ} (C : ℝ) (_hC : 1 ≤ C)
    (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (hp : 2 ≤ p) (g₀ h : ℤ) (k : ℕ) :
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let g := ladderScale g₀ h
    let R := maximalAverage M n e' obs p
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let B := max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p))
    (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
      ENNReal.ofReal C * B →
    (∀ y : Fin d → ℤ, (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) =
      ∫⁻ ω, (R (g k) 0 ω) ^ (2 * p) ∂μ) →
    maximalHistory S n g₀ h k →
    ∀ (y : Fin d → ℤ) (X : Ω → ℝ), AEMeasurable X μ →
    (∀ᵐ ω ∂μ, 0 ≤ X ω) → AEMeasurable (fun ω : Ω ↦ R (g k) y ω) μ →
      (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
        (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
      (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
        ENNReal.ofReal (4 * C) * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (S (g k)) ^ (1 / p) := by
  intro Ω μ g R S B hmax htranslate hist y X hX _ hR
  have hp₀ : 0 < p := by linarith
  have hr : 0 ≤ 1 / p := by positivity
  have h₂ : p * (2 : ℝ) = 2 * p := mul_comm _ _
  have h₂' : (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) := by ring
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (X ω)
  let r : Ω → ℝ≥0∞ := fun ω ↦ R (g k) y ω
  constructor
  · have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hX.ennreal_ofReal.pow_const p) (hR.pow_const p)
    have H' := ENNReal.rpow_le_rpow H hr
    change (∫⁻ ω, (f ω) ^ p * (r ω) ^ p ∂μ) ^ (1 / p) ≤ _ at H'
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr] at H'
    simpa only [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, h₂, h₂'] using H'
  · have hb := history_max_rpow_le S n g₀ h k p hp₀ hist
    have Hb := ENNReal.rpow_le_rpow (hb.1.trans hb.2) hr
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hr] at Hb
    have hb₄ : B ≤ 4 * (S (g k)) ^ (1 / p) := by
      exact Hb.trans (mul_le_mul' (by
        calc
          (4 : ℝ≥0∞) ^ (1 / p) ≤ 4 ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_iff₀ hp₀).2 (by linarith))
          _ = 4 := ENNReal.rpow_one _) le_rfl)
    have htop : (∫⁻ ω, (r ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ ENNReal.ofReal C * B := by
      dsimp only [r]
      rw [htranslate y]
      exact (le_iSup_of_le (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) le_rfl).trans hmax
    have H := htop.trans (mul_le_mul' le_rfl hb₄)
    refine (mul_le_mul' le_rfl H).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    ring

end AZCondensed.Maximal
