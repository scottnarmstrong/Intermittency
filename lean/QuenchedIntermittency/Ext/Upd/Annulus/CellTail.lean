module

public import QuenchedIntermittency.Frozen.Defs.boundedCellError
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Ext.Readout.Homogenization
import QuenchedIntermittency.Ext.Upd.Annulus.Cutoff
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-! # The uniform cell tail

Lemma 10.5(i), `sections/10-bounded.tex:31`.
ABK26's cell estimate already supplies the two weak-Orlicz amplitudes at the
inner cutoff. The constants for small thresholds come from the probability bound by one.
-/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section4.Provider.Proportion
open Algsuperdiff.Section4.Support
open AnomalousScaling

namespace QuenchedIntermittency

/-- Convert the two weak-Orlicz scales to an explicit bound at every positive threshold. -/
theorem twoTerm_tail {A B a : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    ∃ C c g : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < g ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ g →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → ℝ),
          Probability.IsTwoTermBigOWith μ (gammaSigma 2) (gammaSigma (1 / 2)) X
            (A * Real.sqrt γ) (B * Real.exp (-(a / γ))) →
          ∀ u : ℝ, 0 < u →
            μ {ω | u < X ω} ≤
              ENNReal.ofReal (C * Real.exp (-(c * u ^ 2 / γ)) +
                C * Real.exp (-(c * u ^ (1 / 2 : ℝ) * Real.exp (c / γ)))) := by
  let c := min 1 (min ((2 * A) ^ 2)⁻¹ (min (a / 2) ((2 * B) ^ (-(1 / 2 : ℝ)))))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcA : c ≤ ((2 * A) ^ 2)⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hca : c ≤ a / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcB : c ≤ (2 * B) ^ (-(1 / 2 : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let g := (A * a / B) ^ 2
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨Real.exp 1, c, g, Real.one_le_exp (by norm_num), hc, min_le_left _ _, hg, ?_⟩
  intro γ hγ hγg Ω _ μ _ X hscales u hu
  have hBsmall : B * Real.exp (-(a / γ)) ≤ A * Real.sqrt γ := by
    have h1 := Prelim.homog_exp_neg_inv_le ha hγ 1
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, ← div_eq_mul_inv] at h1
    have h2 := Real.sqrt_le_sqrt hγg
    rw [Real.sqrt_sq (by positivity : 0 ≤ A * a / B)] at h2
    have h3 := (le_div_iff₀ hB).1 h2
    calc
      B * Real.exp (-(a / γ)) ≤ B * (a⁻¹ * γ) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        simpa only [div_eq_mul_inv, mul_comm a⁻¹ γ] using h1
      _ = (Real.sqrt γ * B) * Real.sqrt γ / a := by
        conv_lhs => rw [← Real.sq_sqrt hγ.le]
        ring
      _ ≤ A * Real.sqrt γ := by
        apply (div_le_iff₀ ha).2
        simpa only [mul_right_comm A a] using mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg γ)
  by_cases huA : u ≤ 2 * A * Real.sqrt γ
  · have hs : c * u ^ 2 / γ ≤ 1 := by
      apply (div_le_iff₀ hγ).2
      rw [one_mul]
      have hsq := pow_le_pow_left₀ hu.le huA 2
      rw [mul_pow, Real.sq_sqrt hγ.le] at hsq
      have hA0 : 0 < (2 * A) ^ 2 := by positivity
      have hcA' : c * (2 * A) ^ 2 ≤ 1 := (le_div_iff₀ hA0).1
        (by simpa only [one_div] using hcA)
      calc
        c * u ^ 2 ≤ c * ((2 * A) ^ 2 * γ) := mul_le_mul_of_nonneg_left hsq hc.le
        _ ≤ γ := by simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hcA' hγ.le
    have he : 1 ≤ Real.exp 1 * Real.exp (-(c * u ^ 2 / γ)) := by
      rw [← Real.exp_add]
      exact (Real.exp_zero.symm).trans_le (Real.exp_le_exp.mpr (by linarith only [hs]))
    exact (measure_mono (Set.subset_univ _)).trans (by
      rw [measure_univ]
      exact ENNReal.one_le_ofReal.mpr (he.trans (le_add_of_nonneg_right (by positivity))))
  have hposA : 0 < 2 * (A * Real.sqrt γ) := by positivity
  have hposB : 0 < 2 * (B * Real.exp (-(a / γ))) := by positivity
  let t₁ := u / (2 * (A * Real.sqrt γ))
  let t₂ := u / (2 * (B * Real.exp (-(a / γ))))
  have ht₁ : 1 ≤ t₁ := (le_div_iff₀ hposA).2 (by linarith)
  have ht₂ : 1 ≤ t₂ := (le_div_iff₀ hposB).2 (by linarith)
  have ht : A * Real.sqrt γ * t₁ + B * Real.exp (-(a / γ)) * t₂ ≤ u := by
    dsimp [t₁, t₂]
    have hAγ : A * Real.sqrt γ ≠ 0 := by positivity
    have hBγ : B * Real.exp (-(a / γ)) ≠ 0 := by positivity
    field_simp
    linarith
  have h₁ : c * u ^ 2 / γ ≤ t₁ ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have heq : t₁ ^ (2 : ℕ) = ((2 * A) ^ 2)⁻¹ * u ^ 2 / γ := by
      dsimp [t₁]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le]
      ring
    rw [heq]
    gcongr
  have h₂ : c * u ^ (1 / 2 : ℝ) * Real.exp (c / γ) ≤ t₂ ^ (1 / 2 : ℝ) := by
    have heq : t₂ = (u / (2 * B)) * Real.exp (a / γ) := by
      dsimp only [t₂]
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (a / γ)).ne', hB.ne']
    rw [heq, Real.mul_rpow (by positivity : 0 ≤ u / (2 * B)) (Real.exp_pos _).le,
      Real.div_rpow hu.le (by positivity : 0 ≤ 2 * B), ← Real.exp_mul]
    have he : Real.exp (c / γ) ≤ Real.exp ((a / γ) * (1 / 2)) :=
      Real.exp_le_exp.mpr (by rw [show (a / γ) * (1 / 2) = (a / 2) / γ by ring]; gcongr)
    rw [mul_comm c (u ^ (1 / 2 : ℝ)), div_eq_mul_inv (u ^ (1 / 2 : ℝ))]
    rw [← Real.rpow_neg (by positivity : 0 ≤ 2 * B)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcB (by positivity)) he (by positivity) (by positivity)
  have hm := measureReal_upperTail_le_of_isTwoTermBigOWith hscales ht₁ ht₂ ht
  simp only [gammaSigma_inv] at hm
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine hm.trans (add_le_add ?_ ?_)
  · exact (Real.exp_le_exp.mpr (neg_le_neg h₁)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num)))
  · exact (Real.exp_le_exp.mpr (neg_le_neg h₂)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num)))

/-- Lemma 10.5(i). Its range is independent of the bound on the shell-zero field. -/
theorem boundedCellError_tail (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₃ c₆ : ℝ, 1 ≤ C₃ ∧ 0 < c₆ ∧ c₆ ≤ 1 ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (z : Vec d) (n : ℤ) (u : ℝ), 0 < u →
        M.P.toMeasure {ω | u < boundedCellError M z n ω} ≤
          ENNReal.ofReal (C₃ * Real.exp (-(c₆ * u ^ 2 / γ)) +
            C₃ * Real.exp (-(c₆ * u ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ)))) := by
  obtain ⟨D, hD, hcell⟩ := exists_isTwoTermBigOWith_annularErrorObservable d
  let A := Real.sqrt 3 * (annulusPenalty d 2 1 * (D * cstar⁻¹ * (1 / 32 : ℝ)⁻¹))
  let B := Real.sqrt 3 * annulusPenalty d (1 / 2) 1
  let a := D⁻¹ * cstar ^ 3
  have hpen₁ := zero_lt_one.trans_le (one_le_annulusPenalty d (by norm_num : (0 : ℝ) < 2) 1)
  have hpen₂ := zero_lt_one.trans_le (one_le_annulusPenalty d (by norm_num : (0 : ℝ) < 1 / 2) 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, c, g', hC, hc, hc₁, hg', hestimate⟩ := twoTerm_tail hA hB ha
  let g := min ((D⁻¹) ^ 10 * cstar ^ 10) (min (1 / 256) g')
  refine ⟨C, c, hC, hc, hc₁, g, lt_min (by positivity) (lt_min (by norm_num) hg'), ?_⟩
  intro γ hγ hγg M hM z n u hu
  have hgap : M.gamma ≤ (D⁻¹) ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hM.1, hM.2.1]
    exact hγg.trans (min_le_left _ _)
  have hwin : (1 / 32 : ℝ) ∈ Set.Icc (8 * M.gamma) 1 := by
    have := hγg.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hM.1]
    exact ⟨by linarith, by norm_num⟩
  have htail := isTwoTermBigOWith_comp_translateCutoffSample M z (hcell M hgap _ hwin n)
  have hscales : Probability.IsTwoTermBigOWith (Cutoff.cutoffSampleLaw M).toMeasure
      (gammaSigma 2) (gammaSigma (1 / 2))
      (fun ω ↦ annularErrorObservable M n ⟨1 / 32, by norm_num⟩
        (Cutoff.translateCutoffSample z ω)) (A * Real.sqrt γ) (B * Real.exp (-(a / γ))) := by
    convert htail using 1 <;> simp only [A, B, a, hM.1, hM.2.1, div_eq_mul_inv] <;> ring
  have hme : M.P.toMeasure {ω | u < boundedCellError M z n ω} =
      (Cutoff.cutoffSampleLaw M).toMeasure {ω | u <
        annularErrorObservable M n ⟨1 / 32, by norm_num⟩ (Cutoff.translateCutoffSample z ω)} := by
    rw [← Cutoff.map_cutoffSampleLaw_val M, Measure.map_apply measurable_subtype_coe
      (measurableSet_lt measurable_const (measurable_boundedCellError M z n))]
    apply measure_congr
    filter_upwards [boundedCellError_ae_cutoffObservable M z n] with ω hω
    exact congrArg (u < ·) hω
  rw [hme]
  exact hestimate γ hγ (hγg.trans ((min_le_right _ _).trans (min_le_right _ _))) _ _ hscales u hu

end QuenchedIntermittency
