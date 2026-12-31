module

public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section3.Probability.TwoTermOrlicz

/-! # Exponentially small cutoff-defect tails at fixed positive thresholds -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 MeasureTheory Homogenization.IndependentSums
open SpontaneousStochasticity.CoarseObservables

private theorem stretched_tail_all_thresholds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (hX : IsBigOWith μ (gammaSigma s) X a) :
    μ.real {ω | t < X ω} ≤ Real.exp 1 * Real.exp (-(t / a) ^ s) := by
  by_cases h : 1 ≤ t / a
  · have hb := hX h
    rw [gammaSigma_inv, upperTailEvent, show a * (t / a) = t by field_simp] at hb
    exact hb.trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr zero_le_one))
  · have hpow : (t / a) ^ s ≤ 1 := Real.rpow_le_one (div_nonneg ht.le ha.le)
      (le_of_not_ge h) hs.le
    rw [← Real.exp_add]
    exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith only [hpow]))

private theorem cutoff_tail_two_terms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {A c γ t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t)
    (hX : Probability.IsTwoTermBigOWith μ (gammaSigma 2) (gammaSigma (1 / 2)) X
      (A * Real.sqrt γ) (Real.exp (-c / γ))) :
    let b := min ((t / 2) ^ 2 / A ^ 2) (Real.sqrt (t / 2) * (c / 2))
    μ.real {ω | t < X ω} ≤ 2 * Real.exp 1 * Real.exp (-b / γ) := by
  intro b
  obtain ⟨Y, Z, _, _, hY, hZ, _, _, _, hdom, hYtail, hZtail⟩ := hX
  have ht₂ : 0 < t / 2 := div_pos ht (by norm_num)
  have hsub : {ω | t < X ω} ⊆ {ω | t / 2 < Y ω} ∪ {ω | t / 2 < Z ω} := by
    intro ω hω
    by_contra hb
    have hh : ¬ (t / 2 < Y ω) ∧ ¬ (t / 2 < Z ω) := not_or.mp hb
    have h₁ : Y ω ≤ t / 2 := le_of_not_gt hh.1
    have h₂ : Z ω ≤ t / 2 := le_of_not_gt hh.2
    change t < X ω at hω
    linarith only [hω, h₁, h₂, hdom ω]
  have hy : μ.real {ω | t / 2 < Y ω} ≤ Real.exp 1 * Real.exp (-b / γ) := by
    have hh := stretched_tail_all_thresholds hY (by norm_num) ht₂ hYtail
    rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt hγ.le] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    rw [neg_div, neg_le_neg_iff, ← div_div]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hγ.le
  have hz : μ.real {ω | t / 2 < Z ω} ≤ Real.exp 1 * Real.exp (-b / γ) := by
    have hh := stretched_tail_all_thresholds hZ (by norm_num) ht₂ hZtail
    rw [← Real.sqrt_eq_rpow, show (t / 2) / Real.exp (-c / γ) =
        (t / 2) * Real.exp (c / γ) by rw [div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg],
      Real.sqrt_mul ht₂.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul] at hh
    have hmul : c / γ * (1 / 2 : ℝ) = (c / 2) / γ := by ring
    rw [hmul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    rw [neg_div, neg_le_neg_iff]
    calc
      _ ≤ (Real.sqrt (t / 2) * (c / 2)) / γ :=
        div_le_div_of_nonneg_right (min_le_right _ _) hγ.le
      _ = Real.sqrt (t / 2) * ((c / 2) / γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp ((c / 2) / γ)]) (Real.sqrt_nonneg _)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hy hz).trans_eq (by ring)))

/-- For each fixed positive level, the chance of exceeding it on one cutoff
tile is exponentially small in the reciprocal disorder. -/
theorem cutoff_own_scale_defect_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (m : ℤ) (ν : {v : ℝ // 0 < v}) (s : ℝ) (hs : 1 / 512 ≤ s), s ≤ 1 →
            let M := cutoffABKModel P hP ν
            let X := Observable.cutoffHomogenizationError M m
              ⟨s, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 512) hs⟩
            (Cutoff.cutoffSampleLaw M).toMeasure.real {ω | t < X ω} ≤
              2 * Real.exp 1 * Real.exp (-b / γ) := by
  obtain ⟨C, hC, hdef⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let c := C⁻¹ * cstar ^ 3
  let A := C * cstar⁻¹ * 512
  let g := min (C⁻¹ ^ 10 * cstar ^ 10) (1 / 4096)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hg : 8 * g ≤ 1 / 512 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (C⁻¹ ^ 10 * cstar ^ 10) (1 / 4096))
      (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [h]
  refine ⟨g, lt_min (by positivity) (by norm_num), hg, ?_⟩
  intro t ht
  let b := min ((t / 2) ^ 2 / A ^ 2) (Real.sqrt (t / 2) * (c / 2))
  refine ⟨b, lt_min (by positivity) (by positivity), ?_⟩
  intro γ hγ hγg P hP m ν s hs hs₁ M X
  have hsc : s⁻¹ ≤ 512 := (inv_anti₀ (by norm_num) hs).trans_eq (by norm_num)
  have hWin : s ∈ Set.Icc (8 * M.gamma) 1 :=
    ⟨((mul_le_mul_of_nonneg_left hγg (by norm_num : (0 : ℝ) ≤ 8)).trans hg).trans hs, hs₁⟩
  have hreg : M.gamma ≤ C⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [cutoffABKModel_cstar P hP ν]
    exact hγg.trans (min_le_left _ _)
  have hX := (hdef M hreg).1 m s hWin
  rw [cutoffABKModel_cstar P hP ν] at hX
  change Probability.IsTwoTermBigOWith _ _ _ X
    (C * cstar⁻¹ * s⁻¹ * Real.sqrt γ) (Real.exp (-(c * γ⁻¹))) at hX
  rw [show -(c * γ⁻¹) = -c / γ by rw [div_eq_mul_inv, neg_mul]] at hX
  obtain ⟨Y, Z, hY, hZ, _, hB, hXm, hYm, hZm, hdom, htY, htZ⟩ := hX
  have hscale : C * cstar⁻¹ * s⁻¹ * Real.sqrt γ ≤ A * Real.sqrt γ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by positivity)) (Real.sqrt_nonneg _)
  exact cutoff_tail_two_terms hγ ht
    ⟨Y, Z, hY, hZ, mul_pos hA (Real.sqrt_pos.2 hγ), hB, hXm, hYm, hZm, hdom,
      htY.mono_scale hscale, htZ⟩

end SpontaneousStochasticity.Composite
