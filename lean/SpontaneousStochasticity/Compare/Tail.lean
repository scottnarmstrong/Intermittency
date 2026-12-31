module

public import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.Blocks.CenterTails
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Homogenization.Probability.IndependentSums.GammaSigma.Basic

/-! # The probability that clipping changes the upper block -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Elementwise

private theorem comparison_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K η : ℝ}
    (hK : 0 < K) (hη : 0 < η) (hX : IsBigOWith μ (gammaSigma 2) X K) :
    μ.real {ω | η < X ω} ≤ Real.exp 1 * Real.exp (-(η ^ 2 / K ^ 2)) := by
  by_cases h : K ≤ η
  · have H := (isBigOWith_gammaSigma_iff.mp hX) (t := η / K) ((one_le_div hK).mpr h)
    rw [show K * (η / K) = η by field_simp [hK.ne']] at H
    rw [Real.rpow_two, div_pow] at H
    exact H.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zero_le_one))
  · have hq : η ^ 2 / K ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hK)).mpr
      (pow_le_pow_left₀ hη.le (le_of_not_ge h) 2)
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith only [hq]

/-- The probability clause of (e.comparison.tail), with a positive constant
depending only on dimension and the shell normalization. -/
theorem comparison_probability_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 csg : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < csg ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ hd : 2 ≤ d,
              P.toMeasure.real
                {j | comparisonRadius hd / 2 <
                  matrixFrobeniusNorm (Blocks.normalizedUpperBlock P hP nu m h h0 j 0)} ≤
                Real.exp 1 * Real.exp (-(csg * comparisonRadius hd ^ 2 /
                  (c1 * Real.sqrt gamma))) := by
  obtain ⟨g0, C, hg0, hg032, hC, hbound⟩ :=
    Blocks.upperBlock_origin_tail_and_moment d cstar hcstar
  refine ⟨g0, 1 / (4 * C ^ 2), hg0, hg032,
    one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hC)), ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter hd
  have hscale : 0 < c1 * Real.sqrt gamma := mul_pos hc1 (Real.sqrt_pos.mpr hgamma)
  have htail := (hbound gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 hh hquarter).1
  have ht := comparison_gaussian_tail (mul_pos hC (Real.sqrt_pos.mpr hscale))
    (half_pos (comparisonRadius_pos_of_dimension hd)) htail
  convert ht using 3
  rw [mul_pow, Real.sq_sqrt hscale.le]
  field_simp
  ring

private theorem comparisonClip_error_frobenius {d : ℕ} {psi : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (A : Mat d) :
    matrixFrobeniusNorm (comparisonClip psi rho A - A) ≤ matrixFrobeniusNorm A := by
  have h := hpsi _ (div_nonneg (matrixFrobeniusNorm_nonneg A) hrho.le)
  have he : comparisonClip psi rho A - A =
      (psi (matrixFrobeniusNorm A / rho) - 1) • A := by
    rw [sub_smul, one_smul, comparisonClip]
  rw [he]
  open scoped Matrix.Norms.Frobenius in
  simpa only [matrixFrobeniusNorm_eq_matNorm, matNorm_eq_norm, norm_smul, Real.norm_eq_abs]
    using mul_le_of_le_one_left (norm_nonneg A) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩ :
      |psi (matrixFrobeniusNorm A / rho) - 1| ≤ 1)

private theorem comparison_frobenius_continuous {d : ℕ} :
    Continuous (matrixFrobeniusNorm (d := d)) := by
  open scoped Matrix.Norms.Frobenius in
  exact continuous_norm.congr fun A => (matNorm_eq_norm A).symm

private theorem comparison_tail_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hXm : Measurable X) (hYm : Measurable Y)
    (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j) {S : Set Ω} (hS : MeasurableSet S)
    (hle : ∀ j, Y j ≤ S.indicator X j)
    (hi : Integrable (fun j => X j ^ (2 * p)) μ) :
    Integrable (fun j => Y j ^ p) μ ∧
      (∫ j, Y j ^ p ∂μ) ^ (1 / p) ≤
        (∫ j, X j ^ (2 * p) ∂μ) ^ (1 / (2 * p)) * (μ.real S) ^ (1 / (2 * p)) := by
  let f (j : Ω) := X j ^ p
  let g : Ω → ℝ := S.indicator fun _ => 1
  have hfn (j : Ω) : 0 ≤ f j := Real.rpow_nonneg (hX j) _
  have hgn (j : Ω) : 0 ≤ g j := Set.indicator_nonneg (fun _ _ => zero_le_one) j
  have hfm : Measurable f := hXm.pow_const _
  have hsquare (j : Ω) : f j ^ (2 : ℝ) = X j ^ (2 * p) := by
    rw [← Real.rpow_mul (hX j), mul_comm p]
  have hf₂ : MemLp f 2 μ := by
    apply (integrable_norm_rpow_iff hfm.aestronglyMeasurable (by norm_num) (by simp)).mp
    refine hi.congr (ae_of_all _ fun j => ?_)
    change X j ^ (2 * p) = ‖f j‖ ^ (2 : ℝ)
    rw [Real.norm_of_nonneg (hfn j), hsquare]
  have hg₂ : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hS
  have hfg : Integrable (fun j => f j * g j) μ :=
    hf₂.integrable_mul hg₂
  have hpoint (j : Ω) : Y j ^ p ≤ f j * g j := by
    by_cases hj : j ∈ S
    · have h := hle j
      rw [Set.indicator_of_mem hj] at h
      simpa only [g, Set.indicator_of_mem hj, mul_one] using Real.rpow_le_rpow (hY j) h hp.le
    · have hz := le_antisymm ((hle j).trans_eq (Set.indicator_of_notMem hj X)) (hY j)
      simp only [hz, Real.zero_rpow hp.ne', g, Set.indicator_of_notMem hj, mul_zero, le_refl]
  have hint : Integrable (fun j => Y j ^ p) μ := hfg.mono' (hYm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun j => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY j) _)]; exact hpoint j)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ hfn) (ae_of_all _ hgn) (by simpa only [ENNReal.ofReal_ofNat] using hf₂)
    (by simpa only [ENNReal.ofReal_ofNat] using hg₂)
  have hgint : (∫ j, g j ^ (2 : ℝ) ∂μ) = μ.real S := by
    have hgEq : (fun j => g j ^ (2 : ℝ)) = g := by
      funext j
      by_cases hj : j ∈ S <;> simp [g, hj]
    rw [hgEq]
    change (∫ j, S.indicator (fun _ => (1 : ℝ)) j ∂μ) = _
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hsquare, hgint] at hc
  have hXint : 0 ≤ ∫ j, X j ^ (2 * p) ∂μ :=
    integral_nonneg fun j => Real.rpow_nonneg (hX j) _
  refine ⟨hint, ?_⟩
  have h := Real.rpow_le_rpow (integral_nonneg (fun j => Real.rpow_nonneg (hY j) _))
    ((integral_mono hint hfg hpoint).trans hc) (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg hXint _) (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul hXint, ← Real.rpow_mul measureReal_nonneg] at h
  convert h using 3 <;> ring

/-- The probability and Lᵖ error bounds for the clipped upper block,
with the constants and two exponential rates from (e.comparison.tail). -/
theorem comparison_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 csg C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < csg ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (hd : 2 ≤ d) (psi : ℝ → ℝ), Continuous psi →
              (∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) →
              (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), psi t = 1) →
              ∀ (p : ℝ), 1 ≤ p → p ≤ 64 →
                let rho := comparisonRadius hd
                let B j := Blocks.normalizedUpperBlock P hP nu m h h0 j 0
                let X j := matrixFrobeniusNorm (B j)
                let Y j := matrixFrobeniusNorm (clippedUpperBlock P hP nu m h h0 hd psi j 0 - B j)
                P.toMeasure.real {j | rho / 2 < X j} ≤
                  Real.exp 1 * Real.exp (-(csg * rho ^ 2 / (c1 * Real.sqrt gamma))) ∧
                Integrable (fun j => Y j ^ p) P.toMeasure ∧
                  (∫ j, Y j ^ p ∂P.toMeasure) ^ (1 / p) ≤
                    C * Real.exp (-(csg * rho ^ 2 / (2 * p * c1 * Real.sqrt gamma))) := by
  obtain ⟨g0, K, hg0, hg032, hK, hbound⟩ :=
    Blocks.upperBlock_origin_tail_and_moment d cstar hcstar
  let csg := 1 / (4 * K ^ 2)
  let A := gammaMomentConst 2 * (128 : ℝ) ^ (2 : ℝ)⁻¹ * K
  let C := A * Real.exp 1
  have hcsg : 0 < csg := by dsimp [csg]; positivity
  have hA : 0 < A := mul_pos
    (mul_pos (gammaMomentConst_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)) hK
  refine ⟨g0, csg, C, hg0, hg032, hcsg, mul_pos hA (Real.exp_pos _), ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter hd psi hcont hpsi hone
    p hp hp64 rho B X Y
  let D := c1 * Real.sqrt gamma
  let b := csg * rho ^ 2 / D
  let S := {j | rho / 2 < X j}
  have hD : 0 < D := mul_pos hc1 (Real.sqrt_pos.mpr hgamma)
  have hD1 : D ≤ 1 := by
    have hg : gamma ≤ 1 := hsmall.trans (hg032.trans (by norm_num))
    have hr : Real.sqrt gamma ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg
    simpa only [one_mul] using mul_le_mul hc1le hr (Real.sqrt_nonneg _) zero_le_one
  have hscale : 0 < K * Real.sqrt D := mul_pos hK (Real.sqrt_pos.mpr hD)
  have hrho : 0 < rho := comparisonRadius_pos_of_dimension hd
  have htail : IsBigOWith P.toMeasure (gammaSigma 2) X (K * Real.sqrt D) :=
    (hbound gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 hh hquarter).1
  have hprob : P.toMeasure.real S ≤ Real.exp 1 * Real.exp (-b) := by
    have ht := comparison_gaussian_tail hscale (half_pos hrho) htail
    have he : (rho / 2) ^ 2 / (K * Real.sqrt D) ^ 2 = b := by
      rw [mul_pow, Real.sq_sqrt hD.le]
      dsimp only [b, csg]
      field_simp
      ring
    rwa [he] at ht
  have hB : Measurable B := by
    unfold B Blocks.normalizedUpperBlock
    exact ((measurable_pi_apply (0 : Vec d)).comp
      (Blocks.finiteShellIncrement_measurable_realization _ _)).const_smul
      (effectiveDiffusivity P hP m nu : ℝ)⁻¹
  have hXm : Measurable X := comparison_frobenius_continuous.measurable.comp hB
  let : MeasurableSub₂ (Mat d) := inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hYm : Measurable Y := comparison_frobenius_continuous.measurable.comp
    (((continuous_comparisonClip hcont rho).measurable.comp hB).sub hB)
  have hXn (j : ShellSequence d) : 0 ≤ X j := matrixFrobeniusNorm_nonneg _
  have hYn (j : ShellSequence d) : 0 ≤ Y j := matrixFrobeniusNorm_nonneg _
  have hS : MeasurableSet S := measurableSet_lt measurable_const hXm
  have hYle (j : ShellSequence d) : Y j ≤ S.indicator X j := by
    by_cases hj : j ∈ S
    · rw [Set.indicator_of_mem hj]
      exact comparisonClip_error_frobenius hrho hpsi (B j)
    · rw [Set.indicator_of_notMem hj]
      have hBsmall : matrixFrobeniusNorm (B j) ≤ rho / 2 := le_of_not_gt hj
      change matrixFrobeniusNorm (comparisonClip psi rho (B j) - B j) ≤ 0
      rw [comparisonClip_eq_self hrho hone hBsmall, sub_self]
      simp [matrixFrobeniusNorm, matrixFrobeniusNormSq]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2 : 1 ≤ 2 * p := by linarith
  have hi := integrable_rpow_of_isBigOWith_gammaSigma (p := 2 * p)
    (by norm_num) hscale hp2 hXn hXm.aemeasurable htail
  obtain ⟨hYi, hCS⟩ := comparison_tail_cauchy_schwarz hp0 hXm hYm hXn hYn hS hYle hi
  refine ⟨hprob, hYi, hCS.trans ?_⟩
  have hK' : K * Real.sqrt D ≤ K := by
    have hh := Real.sqrt_le_sqrt hD1
    rw [Real.sqrt_one] at hh
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hK.le
  have hXtail := integral_rpow_le_of_isBigOWith_gammaSigma (p := 2 * p)
    (by norm_num) hK hp2 hXn hXm.aemeasurable (htail.mono_scale hK')
  let A' := gammaMomentConst 2 * (2 * p) ^ (2 : ℝ)⁻¹ * K
  have hA' : 0 ≤ A' := mul_nonneg
    (mul_nonneg (gammaMomentConst_pos (by norm_num)).le (Real.rpow_nonneg (by positivity) _)) hK.le
  have hA'le : A' ≤ A := by
    apply mul_le_mul_of_nonneg_right _ hK.le
    apply mul_le_mul_of_nonneg_left _ (gammaMomentConst_pos (by norm_num)).le
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hXmoment : (∫ j, X j ^ (2 * p) ∂P.toMeasure) ^ (1 / (2 * p)) ≤ A := by
    refine (Real.rpow_le_rpow (integral_nonneg (fun j => Real.rpow_nonneg (hXn j) _))
      hXtail (by positivity)).trans ?_
    change (A' ^ (2 * p)) ^ (1 / (2 * p)) ≤ A
    rw [← Real.rpow_mul hA', mul_one_div_cancel (by positivity : 2 * p ≠ 0), Real.rpow_one]
    exact hA'le
  have hpm : (P.toMeasure.real S) ^ (1 / (2 * p)) ≤
      Real.exp 1 * Real.exp (-(b / (2 * p))) := by
    apply (Real.rpow_le_rpow measureReal_nonneg hprob (by positivity)).trans
    rw [Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul]
    rw [one_mul, neg_mul, mul_one_div]
    have hp₂ : (1 : ℝ) / (2 * p) ≤ 1 := (div_le_one (by positivity)).mpr hp2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp₂) (Real.exp_nonneg _)
  have he : b / (2 * p) = csg * rho ^ 2 / (2 * p * c1 * Real.sqrt gamma) := by
    dsimp only [b, D]
    field_simp
  rw [← he]
  exact (mul_le_mul hXmoment hpm (Real.rpow_nonneg measureReal_nonneg _) hA.le).trans_eq
    (mul_assoc A (Real.exp 1) _).symm

end SpontaneousStochasticity.Compare
