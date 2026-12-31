module

public import SpontaneousStochasticity.Depth.Regularity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import SpontaneousStochasticity.Shell.Restrictions

/-! # Exponential moments of the local top-cube depth -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

private theorem energy_exponential_moment_of_tail {C rate D : ℝ}
    (hC : 0 ≤ C) (hDrate : D < rate) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (N : Ω → ℕ∞), Measurable N →
      (∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ N ω} ≤ ENNReal.ofReal (C * Real.exp (-rate * (k : ℝ)))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (D * ((N ω).toNat : ℝ))) ∂μ) ≤ ENNReal.ofReal B := by
  let a (n : ℕ) := Real.exp ((D - rate) * (n : ℝ))
  have ha (n : ℕ) : 0 ≤ a n := Real.exp_nonneg _
  have hs : Summable a := by
    have hlt : Real.exp (D - rate) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.2 hDrate)
    simpa only [a, ← Real.exp_nat_mul, mul_comm] using
      summable_geometric_of_lt_one (Real.exp_nonneg _) hlt
  let K := C * Real.exp D
  have hK : 0 ≤ K := mul_nonneg hC (Real.exp_nonneg _)
  let B := 1 + ∑' n : ℕ, K * a n
  have hsum : 0 ≤ ∑' n : ℕ, K * a n := tsum_nonneg fun n => mul_nonneg hK (ha n)
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro Ω _ μ _ N hN htail
  let S (n : ℕ) := {ω | (n : ℕ∞) ≤ N ω}
  let f (n : ℕ) : Ω → ℝ≥0∞ :=
    (S n).indicator (fun _ => ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))))
  have hS (n : ℕ) : MeasurableSet (S n) := hN (Set.to_countable (Set.Ici (n : ℕ∞))).measurableSet
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hS n)
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (D * ((N ω).toNat : ℝ))) ≤ 1 + ∑' n, f n ω := by
    cases h : (N ω).toNat with
    | zero =>
      rw [Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_add_of_nonneg_right zero_le
    | succ n =>
      have hn : (n : ℕ∞) ≤ N ω :=
        (Nat.cast_le.mpr (show n ≤ (N ω).toNat by omega)).trans (ENat.natCast_toNat_le_self _)
      calc
        _ = f n ω := by
          rw [Nat.cast_succ]
          unfold f
          rw [Set.indicator_of_mem (show ω ∈ S n from hn)]
        _ ≤ ∑' j, f j ω := ENNReal.le_tsum (f := fun j => f j ω) n
        _ ≤ _ := le_add_of_nonneg_left zero_le
  calc
    _ ≤ ∫⁻ ω, (1 + ∑' n, f n ω) ∂μ := lintegral_mono he
    _ = 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))) * μ (S n) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => (hf n).aemeasurable)]
      congr 1
      apply tsum_congr
      intro n
      simp only [f, lintegral_indicator (hS n), lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal B := by
      dsimp only [B]
      rw [ENNReal.ofReal_add zero_le_one hsum, ENNReal.ofReal_one,
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK (ha n)) (hs.mul_left K)]
      apply add_le_add_right
      apply ENNReal.tsum_le_tsum
      intro n
      refine (mul_le_mul_right (htail n) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      dsimp only [K, a]
      rw [← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2
      ring_nf

/-- At the top cube choose the depth exponent α = 1 − C_A√γ. The
geometric tail then gives the uniform moment of 3^(64 d N) used in
sections/06-rate.tex:77–88. -/
theorem block_top_depth_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg CA γ₀ B : ℝ, 1 ≤ Creg ∧ Creg ≤ CA ∧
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
  obtain ⟨_, _, Creg, γlim, _, _, hCreg, hlim, hlim32, _, hdepth⟩ :=
    Depth.local_cutoff_regularity d cstar hcstar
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
  refine ⟨Creg, CA, γ₀, B, hCreg, hCA, hDrate, hγ₀, hγlim.trans hlim32, hB, ?_⟩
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
