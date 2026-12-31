module

public import SpontaneousStochasticity.Bilinear.UpperShellMoment
public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Bilinear.DepthFactors
import SpontaneousStochasticity.Bilinear.PairFactorMoments
import SpontaneousStochasticity.Pairing.Law

/-! # The expectation of the local score times the common cell amplifier -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Pairing PairingScaling Set
open scoped ENNReal

/-- Sum the upper-shell and depth moments against the fourth moment of
the cell score, using the exponents in sections/06-rate.tex:394. -/
theorem bilinear_cell_amplifier_moment (d : ℕ) (cstar Creg : ℝ)
    (hcs : 0 < cstar) (hCreg : 0 < Creg) :
    ∃ (gamma0 C : ℝ), 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 →
        let β := Creg * Real.sqrt γ
        β < 1 / 2 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (n : ℤ) (z : Vec d) (ν : {v : ℝ // 0 < v}) (X : ShellSequence d → ℕ),
          Measurable X →
          (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
            ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) →
          let s := (effectiveDiffusivity P hP n ν : ℝ)
          let H := bilinear_shell_factor (γ := γ) n z s
          let Z (j : ShellSequence d) := ENNReal.ofReal ((3 : ℝ) ^ (β * (X j : ℝ)))
          let Y (j : ShellSequence d) := localPairingRandomScore hP Creg n ν z j * ((1 + H j) * Z j) ^ 2
          Measurable Y ∧
            (∫⁻ j, Y j ∂P.toMeasure) ≤ localPairingFourthMoment hP Creg n ν * ENNReal.ofReal C := by
  obtain ⟨gH, CH, hgH, hgHcap, hCH, hH⟩ := bilinear_shell_factor_moment d cstar hcs
  let p : ℝ := 16 / 3
  let t := (2 * p * Real.log 3)⁻¹
  have hp : 0 < p := by norm_num [p]
  have ht : 0 < t := by dsimp only [t]; positivity
  let gamma0 := min gH (t ^ 2)
  let A := (CH * Real.sqrt p) ^ p
  let B := Creg * Real.exp (Creg ^ 2) / (1 - Real.exp (-Creg / 2))
  let C := ((2 : ℝ) ^ p * (1 + A) * B) ^ (3 / 8 : ℝ)
  have hB : 0 < B := by
    dsimp only [B]
    apply div_pos (by positivity)
    exact sub_pos.mpr (Real.exp_lt_one_iff.2 (by linarith only [hCreg]))
  refine ⟨gamma0, C, lt_min hgH (sq_pos_of_pos ht),
    (min_le_left _ _).trans hgHcap, by dsimp only [C, A]; positivity, ?_⟩
  intro γ hγ hsmall β hβ P hP n z ν X hXm htail s H Z Y
  have hsmallH := hsmall.trans (min_le_left gH (t ^ 2))
  have hγ₁ : γ ≤ 1 := (hsmallH.trans hgHcap).trans (by norm_num)
  have hp₁ : 1 ≤ p := by norm_num [p]
  obtain ⟨hHm, hHmmt⟩ := hH γ hγ hsmallH P hP n z ν p hp₁
  have hHmmt' : (∫⁻ j, H j ^ p ∂P.toMeasure) ≤ ENNReal.ofReal A := by
    refine hHmmt.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right hp.le hγ₁)) hCH.le
  have hZm : Measurable Z :=
    (Measurable.of_discrete
      (f := fun m : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (β * (m : ℝ))))).comp hXm
  have hZsmall : p * β * Real.log 3 ≤ Creg / 2 := by
    have h := Real.sqrt_le_sqrt (hsmall.trans (min_le_right gH (t ^ 2)))
    rw [Real.sqrt_sq ht.le] at h
    change p * (Creg * Real.sqrt γ) * Real.log 3 ≤ Creg / 2
    calc
      _ = (p * Creg * Real.log 3) * Real.sqrt γ := by ring
      _ ≤ (p * Creg * Real.log 3) * t := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp only [t]; field_simp
  have hZmmt := bilinear_depth_rpow_moment hXm hCreg hp.le hZsmall htail
  have hβ₀ : 0 ≤ β := mul_nonneg hCreg.le (Real.sqrt_nonneg _)
  have hR : Measurable (localPairingRandomScore hP Creg n ν z) :=
    (measurable_localPairingRandomScore hP Creg hβ₀ hβ n ν z).mono
      (Shell.restrictionSigma_le_ambient (Iic n) _) le_rfl
  have hmult : Measurable (fun j => ((1 + H j) * Z j) ^ (2 : ℕ)) :=
    ((measurable_const.add hHm).mul hZm).pow_const _
  refine ⟨hR.mul hmult, ?_⟩
  apply (lintegral_cutoff_pairing_le hP Creg hβ₀ hβ n ν z hmult.aemeasurable
    (Filter.Eventually.of_forall (fun _ => le_rfl))).trans
  apply mul_le_mul_right ?_ _
  refine (bilinear_pair_factor_moment hHm hZm).trans ?_
  change (((2 : ℝ≥0∞) ^ p * (1 + ∫⁻ j, H j ^ p ∂P.toMeasure)) *
    (∫⁻ j, Z j ^ p ∂P.toMeasure)) ^ (3 / 8 : ℝ) ≤ ENNReal.ofReal C
  refine (ENNReal.rpow_le_rpow (mul_le_mul'
    (mul_le_mul_right (add_le_add le_rfl hHmmt') _) hZmmt) (by norm_num)).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

end SpontaneousStochasticity.Bilinear
