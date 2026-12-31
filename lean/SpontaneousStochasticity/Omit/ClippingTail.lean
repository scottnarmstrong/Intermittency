module

public import SpontaneousStochasticity.Compare.Clipping
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Compare.Tail
import SpontaneousStochasticity.Compare.Radius

/-! # The negligible clipped part of the upper skew -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Compare
open scoped ENNReal

private theorem omission_exp_inv_le_square {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    Real.exp (-(b / t)) ≤ 4 * t ^ 2 / b ^ 2 := by
  let z := b / (2 * t)
  have hz : 0 < z := div_pos hb (by positivity)
  have h := (Real.add_one_le_exp z).trans' (le_add_of_nonneg_right zero_le_one)
  have hinv := inv_anti₀ hz h
  have he : Real.exp (-(b / t)) = (Real.exp z)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    dsimp only [z]
    ring
  rw [he]
  refine (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 2).trans_eq ?_
  dsimp only [z]
  field_simp
  ring

private theorem omission_memLp_of_nonneg_pow16 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (hi : Integrable (fun ω => Y ω ^ (16 : ℝ)) μ) : MemLp Y 16 μ := by
  have hm : AEStronglyMeasurable Y μ := by
    have hh := hi.aestronglyMeasurable.aemeasurable.pow_const (1 / 16 : ℝ)
    apply hh.aestronglyMeasurable.congr
    exact ae_of_all _ fun ω => by
      change (Y ω ^ (16 : ℝ)) ^ (1 / 16 : ℝ) = Y ω
      rw [← Real.rpow_mul (hY ω), show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one]
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 16) (by norm_num)
    (by norm_num) hm).2
  have he (ω : Ω) : ‖Y ω‖ₑ ^ (16 : ℝ) = ‖Y ω ^ (16 : ℝ)‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hY ω),
      abs_of_nonneg (Real.rpow_nonneg (hY ω) _), ENNReal.ofReal_rpow_of_nonneg (hY ω) (by norm_num)]
  rw [ENNReal.toReal_ofNat]
  simp_rw [he]
  exact hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral

/-- After decreasing the disorder ceiling at fixed ε, the clipping
error of the actual upper skew has L¹⁶ norm at most ε√γ, as used in
sections/05-contraction.tex:227. -/
theorem exists_omission_clipping_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d) :
    ∀ eps : ℝ, 0 < eps →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ h₀ : ℤ, 1 ≤ h₀ →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h₀ : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (psi : ℝ → ℝ), Continuous psi →
              (∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) →
              (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), psi t = 1) →
              let Y := fun j => matrixFrobeniusNorm
                (clippedUpperBlock P hP nu m h h₀ hd psi j 0 - Blocks.normalizedUpperBlock P hP nu m h h₀ j 0)
              MemLp Y 16 P.toMeasure ∧
                eLpNorm Y 16 P.toMeasure ≤ ENNReal.ofReal (eps * Real.sqrt gamma) := by
  intro eps heps
  obtain ⟨g, csg, C, hg, hg₃₂, hcsg, hC, htail⟩ := comparison_tail d cstar hcstar
  let b := csg * comparisonRadius hd ^ 2 / 32
  have hb : 0 < b := div_pos (mul_pos hcsg (sq_pos_of_pos (comparisonRadius_pos_of_dimension hd))) (by norm_num)
  let t₀ := eps * b ^ 2 / (4 * C)
  have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity
  refine ⟨min g (t₀ ^ 2), lt_min hg (sq_pos_of_pos ht₀), (min_le_left _ _).trans hg₃₂, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h₀ hh₀ h hh hquarter psi hcont hpsi hone Y
  obtain ⟨_, hi, hbound⟩ := htail gamma hgamma (hsmall.trans (min_le_left _ _))
    P hP nu m c1 hc1 hc1le h₀ hh₀ hh hquarter hd psi hcont hpsi hone 16 (by norm_num) (by norm_num)
  have hY (ω : ShellSequence d) : 0 ≤ Y ω := matrixFrobeniusNorm_nonneg _
  have hm : MemLp Y 16 P.toMeasure := omission_memLp_of_nonneg_pow16 hY hi
  refine ⟨hm, ?_⟩
  rw [← ofReal_lpNorm hm]
  apply ENNReal.ofReal_le_ofReal
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hY _)]
  let t := Real.sqrt gamma
  have ht : 0 < t := Real.sqrt_pos.mpr hgamma
  have hts : t ≤ t₀ := by
    apply (sq_le_sq₀ ht.le ht₀.le).mp
    rw [Real.sq_sqrt hgamma.le]
    exact hsmall.trans (min_le_right _ _)
  have hbase : b / t ≤ b / (c1 * t) :=
    div_le_div_of_nonneg_left hb.le (mul_pos hc1 ht) (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc1le) ht.le])
  have hex : csg * comparisonRadius hd ^ 2 / (2 * 16 * c1 * t) = b / (c1 * t) := by
    dsimp only [b]
    ring
  calc
    _ ≤ C * Real.exp (-(b / (c1 * t))) := by
      rw [← hex]
      simpa only [one_div] using hbound
    _ ≤ C * Real.exp (-(b / t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbase)) hC.le
    _ ≤ C * (4 * t ^ 2 / b ^ 2) := mul_le_mul_of_nonneg_left (omission_exp_inv_le_square hb ht) hC.le
    _ ≤ eps * t := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hb)).2
      have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hts
      nlinarith only [mul_le_mul_of_nonneg_right hh ht.le]

end SpontaneousStochasticity.Omit
