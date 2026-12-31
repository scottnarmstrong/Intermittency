module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import SpontaneousStochasticity.Depth.AdmissibleRegularity
import all SpontaneousStochasticity.Energy.DepthMoments
import SpontaneousStochasticity.Shell.Restrictions

/-! # Exponential moments of the local top-cube depth at a supplied constant -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

/-- At the top cube choose the depth exponent α = 1 − C_A√γ. The
geometric tail then gives the uniform moment of 3^(64 d N) used in
sections/06-rate.tex:77–88. -/
theorem block_top_depth_moment_of_admissible (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ CA γ₀ B : ℝ, 1 ≤ Creg ∧ Creg ≤ CA ∧
      64 * (d : ℝ) * Real.log 3 < CA ^ 2 / Creg ∧
      0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < B ∧
      ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P),
        0 < γ → γ ≤ γ₀ → ∀ (ν : {v : ℝ // 0 < v}) (j : ℤ) (z : Vec d),
        let α := 1 - CA * Real.sqrt γ
        let N := CutoffRegularity.localCutoffDepth hP ν α Creg j j z
        1 / 2 ≤ α ∧ α ≤ 1 - Creg * Real.sqrt γ ∧ Measurable N ∧
          (∀ᵐ ω ∂P.toMeasure, N ω < ⊤) ∧
          (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (64 * (d : ℝ) * ((N ω).toNat : ℝ))) ∂P.toMeasure) ≤
            ENNReal.ofReal B := by
  obtain ⟨_, _, γlim, _, _, hCreg, hlim, hlim32, _, hdepth⟩ :=
    Depth.local_cutoff_regularity_of_admissible d cstar Creg hreg
  let D := 64 * (d : ℝ) * Real.log 3
  have hD₀ : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
    (Real.log_nonneg (by norm_num))
  let CA := (D + 1) * Creg
  have hCreg₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hCA : Creg ≤ CA := by
    change Creg ≤ (D + 1) * Creg
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ D + 1 by linarith only [hD₀]) hCreg₀.le
  have hCA₀ := hCreg₀.trans_le hCA
  let rate := CA ^ 2 / Creg
  have hDrate : D < rate := calc
    D < D + 1 := lt_add_of_pos_right _ zero_lt_one
    _ ≤ CA := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hCreg (show 0 ≤ D + 1 by positivity))
    _ ≤ rate := (le_div_iff₀ hCreg₀).mpr (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hCA hCA₀.le)
  let γ₀ := min γlim ((2 * CA)⁻¹ ^ 2)
  have hγ₀ : 0 < γ₀ := lt_min hlim (by positivity)
  have hγlim : γ₀ ≤ γlim := min_le_left _ _
  let C := Creg * Real.exp (rate * Creg)
  obtain ⟨B, hB, hmoment⟩ := energy_exponential_moment_of_tail
    (C := C) (mul_nonneg hCreg₀.le (Real.exp_nonneg _)) hDrate
  refine ⟨CA, γ₀, B, hCreg, hCA, hDrate, hγ₀, hγlim.trans hlim32, hB, ?_⟩
  intro γ P hP hγ hsmall ν j z α N
  have hinv : 0 < (2 * CA)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hCA₀)
  have hs := Real.sqrt_le_sqrt (hsmall.trans (min_le_right γlim ((2 * CA)⁻¹ ^ 2)))
  rw [Real.sqrt_sq hinv.le] at hs
  have hs' : CA * Real.sqrt γ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hs hCA₀.le).trans_eq ?_
    field_simp
  have hα : 1 / 2 ≤ α := by
    change 1 / 2 ≤ 1 - CA * Real.sqrt γ
    linarith only [hs']
  have hα' : α ≤ 1 - Creg * Real.sqrt γ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hCA (Real.sqrt_nonneg _)) 1
  obtain ⟨hN, hE, hprob, _, htail⟩ := hdepth hP (hsmall.trans hγlim) j j le_rfl
    z ν α (by linarith only [hα]) hα'
  have hN' : Measurable N :=
    hN.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hf : ∀ᵐ ω ∂P.toMeasure, N ω < ⊤ := by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).mpr hprob] with ω hω
    exact (hω j le_rfl).trans_lt (ENat.natCast_lt_top _)
  have hrate : (1 - α) ^ 2 / (Creg * γ) = rate := by
    change (1 - (1 - CA * Real.sqrt γ)) ^ 2 / (Creg * γ) = CA ^ 2 / Creg
    rw [sub_sub_cancel, mul_pow, Real.sq_sqrt hγ.le]
    field_simp
  have ht (k : ℕ) : P.toMeasure {ω | (k : ℕ∞) ≤ N ω} ≤
      ENNReal.ofReal (C * Real.exp (-rate * (k : ℝ))) := by
    refine (htail k).trans_eq ?_
    have he : -((1 - α) ^ 2 * ((k : ℝ) - Creg)) / (Creg * γ) =
        rate * Creg + (-rate * (k : ℝ)) := by
      calc
        _ = -(((1 - α) ^ 2 / (Creg * γ)) * ((k : ℝ) - Creg)) := by ring
        _ = _ := by rw [hrate]; ring
    rw [he, Real.exp_add]
    simp only [C, mul_assoc]
  refine ⟨hα, hα', hN', hf, ?_⟩
  have he (n : ℕ) : (3 : ℝ) ^ (64 * (d : ℝ) * (n : ℝ)) = Real.exp (D * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp only [D]
    ring
  simpa only [he] using hmoment P.toMeasure N hN' ht

end SpontaneousStochasticity.Energy
