module

public import Algsuperdiff.Frozen.Section3.InductionBounds
import Homogenization.Probability.IndependentSums.WeakOrlicz

/-! # The uniform induction bound used in the omission homogenization step -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section3 Homogenization.IndependentSums

/-- The induction bound at every cutoff, with the single parameter needed by
ABK Proposition 3.23 in `sections/05-contraction.tex:220–224`. Both weak
Orlicz scales are increased and the two witnesses are preserved. -/
theorem exists_omission_induction_envelope (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ ((E : ℝ)⁻¹) ^ 10 →
        ∀ k : ℤ, ∀ s : ℝ, ∀ hsWindow : s ∈ Set.Icc (8 * M.gamma) 1,
          Probability.IsTwoTermBigOWith
            (Cutoff.cutoffSampleLaw M).toMeasure (gammaSigma 2) (gammaSigma (1 / 2))
            (Observable.cutoffHomogenizationError M k
              ⟨s, (mul_pos (by norm_num : (0 : ℝ) < 8)
                M.shellPrefix.gamma_pos).trans_le hsWindow.1⟩)
            ((E : ℝ) * s⁻¹ * Real.sqrt M.gamma)
            (s⁻¹ ^ 2 * Real.exp (-(((E : ℝ)⁻¹) ^ 3 * M.gamma⁻¹))) := by
  obtain ⟨C, hC, hInduction⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let D := max 15 C
  have hD₁ : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 15).trans (le_max_left 15 C)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hCD : C ≤ D := le_max_right 15 C
  have hCD₃ : C ≤ D ^ 3 := hCD.trans (le_self_pow₀ hD₁ (by norm_num))
  let E : {E : ℝ // 1 ≤ E} := ⟨max 1 (D * cstar⁻¹), le_max_left _ _⟩
  have hDE : D * cstar⁻¹ ≤ (E : ℝ) := le_max_right _ _
  have hE : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  have hinv : (E : ℝ)⁻¹ ≤ D⁻¹ * cstar := by
    calc
      (E : ℝ)⁻¹ ≤ (D * cstar⁻¹)⁻¹ := inv_anti₀ (mul_pos hD (inv_pos.mpr hcstar)) hDE
      _ = _ := by rw [mul_inv, inv_inv]
  have hinvC : (E : ℝ)⁻¹ ≤ C⁻¹ * cstar :=
    hinv.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC hCD) hcstar.le)
  have hinvC₃ : (E : ℝ)⁻¹ ^ (3 : ℕ) ≤ C⁻¹ * cstar ^ (3 : ℕ) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hE.le) hinv 3).trans ?_
    rw [mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hCD₃) (pow_nonneg hcstar.le 3)
  refine ⟨E, (mul_le_mul_of_nonneg_right (le_max_left 15 C) (inv_nonneg.mpr hcstar.le)).trans
    hDE, ?_⟩
  intro M hDisorder hsmall k s hsWindow
  have hs : 0 < s := (mul_pos (by norm_num : (0 : ℝ) < 8)
    M.shellPrefix.gamma_pos).trans_le hsWindow.1
  have hIndSmall : M.gamma ≤ C⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hDisorder, ← mul_pow]
    exact hsmall.trans (pow_le_pow_left₀ (inv_nonneg.mpr hE.le) hinvC 10)
  obtain ⟨Y, Z, hΨ₁, hΨ₂, hA₁, hA₂, hX, hY, hZ, hsum, hfirst, hsecond⟩ :=
    (hInduction M hIndSmall).1 k s hsWindow
  have hscale₁ : C * (Disorder.cstar M)⁻¹ * s⁻¹ * Real.sqrt M.gamma ≤
      (E : ℝ) * s⁻¹ * Real.sqrt M.gamma := by
    rw [hDisorder]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hCD (inv_nonneg.mpr hcstar.le)).trans hDE)
      (inv_nonneg.mpr hs.le)) (Real.sqrt_nonneg _)
  have hscale₂ : Real.exp (-(C⁻¹ * (Disorder.cstar M) ^ 3 * M.gamma⁻¹)) ≤
      s⁻¹ ^ 2 * Real.exp (-(((E : ℝ)⁻¹) ^ 3 * M.gamma⁻¹)) := by
    rw [hDisorder]
    calc
      _ ≤ Real.exp (-(((E : ℝ)⁻¹) ^ 3 * M.gamma⁻¹)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hinvC₃
          (inv_nonneg.mpr M.shellPrefix.gamma_pos.le)))
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ ((one_le_inv₀ hs).mpr hsWindow.2))
  exact ⟨Y, Z, hΨ₁, hΨ₂, hA₁.trans_le hscale₁, hA₂.trans_le hscale₂, hX, hY, hZ, hsum,
    hfirst.mono_scale hscale₁, hsecond.mono_scale hscale₂⟩

end SpontaneousStochasticity.Omit
