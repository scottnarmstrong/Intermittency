module

public import AnomalousScaling.Ext.Readout.Homogenization
import QuenchedIntermittency.Ext.Upd.Annulus.CellTail
import QuenchedIntermittency.Ext.Upd.Annulus.TruncatedMoment
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Root.Moments.Levels
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Moments at a cell's matched cutoff

The truncated square and the rare large-error term of the estimate in
`sections/10-bounded.tex:61–67` use the matched scale AZ error, before
the higher shell band has been added.
-/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Tail AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace QuenchedIntermittency

/-- Subcritical exponential moment and the rare-event sixth moment at the matching cutoff. -/
theorem matchedCutoff_moments (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ B a slope g : ℝ, 1 ≤ B ∧ 0 < a ∧ 0 < slope ∧ 0 < g ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
        IsRotationInvariant M → ∀ (k : ℤ) (x : Vec d),
        let E (ω : ℤ → ShellField d) := homogErrorS (1 / 32) 1 x k
          (coeffField M.nu k ω).toFun (sigmaBar M k)
        let Y (ω : ℤ → ShellField d) := if E ω ≤ 1 then E ω ^ 2 / γ else 0
        Measurable E ∧
        (Integrable (fun ω ↦ Real.exp (slope * Y ω)) M.P.toMeasure ∧
          ∫ ω, Real.exp (slope * Y ω) ∂M.P.toMeasure ≤ B) ∧
        (∫⁻ ω, (if 1 < E ω then ENNReal.ofReal (E ω) ^ 6 else 0) ∂M.P.toMeasure) ≤
          ENNReal.ofReal (B * Real.exp (-(a / γ))) := by
  obtain ⟨C, G, hC, hG, hErr⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  have hC₀ := zero_lt_one.trans_le hC
  let A := C * (1 / 32 : ℝ)⁻¹
  let a₀ := C⁻¹
  obtain ⟨C', c, g', hC', hc₀, hc₁, hg', htail⟩ :=
    twoTerm_tail (A := A) (B := 1) (a := a₀) (by dsimp only [A]; positivity)
      one_pos (inv_pos.mpr hC₀)
  let a := c ^ 2 / 2
  let m := (A * Real.sqrt 12) ^ (6 : ℕ)
  let B := max (1 + C') (m * Real.sqrt (2 * C'))
  let g := min G (min (1 / 256) (min ((12 * C)⁻¹) (min g' a)))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hB : 1 + C' ≤ B := le_max_left _ _
  have hm₀ : 0 ≤ m := by dsimp only [m]; positivity
  have hBM : m * Real.sqrt (2 * C') ≤ B := le_max_right _ _
  have hg : 0 < g := lt_min hG.1 (lt_min (by norm_num) (lt_min (by positivity) (lt_min hg' ha)))
  refine ⟨B, a, c / 4, g, by linarith only [hB, hC'], ha, by positivity, hg, ?_⟩
  intro γ hγ hγg M hM hrot k x E Y
  let μ := M.P.toMeasure
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hγG : γ ≤ G := hγg.trans (min_le_left _ _)
  have hγ₁ : γ ≤ 1 := hγG.trans (hG.2.trans (by norm_num))
  have hs : (1 / 32 : ℝ) ∈ Set.Icc (8 * γ) 1 := by
    have := hγg.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨by linarith, by norm_num⟩
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hE : Measurable E := measurable_rootHomogError M h₁ x k k (by norm_num) hσ
  have hE₀ (ω : ℤ → ShellField d) : 0 ≤ E ω := homogErrorS_nonneg (by norm_num) ..
  obtain ⟨⟨U, V, hU, hV, hdom, hUtail, hVtail⟩, hmoment⟩ :=
    hErr γ M hM hrot hγG k (1 / 32) hs 1 h₁ x
  have htwo : Probability.IsTwoTermBigOWith μ (gammaSigma 2) (gammaSigma (1 / 2))
      E (A * Real.sqrt γ) (1 * Real.exp (-(a₀ / γ))) := by
    refine isTwoTermBigOWith_of_ae_le (Probability.isAdmissibleTail_gammaSigma (by norm_num))
      (Probability.isAdmissibleTail_gammaSigma (by norm_num))
      (A₁ := A * Real.sqrt γ) (A₂ := 1 * Real.exp (-(a₀ / γ)))
      (by dsimp only [A]; positivity) (by positivity) hE hU hV hdom hUtail ?_
    simpa only [one_mul, a₀, div_eq_mul_inv, mul_inv, neg_mul, neg_div, mul_comm C⁻¹ γ⁻¹] using hVtail
  have ht := htail γ hγ
    (hγg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))) μ E htwo
  have hmgf := truncatedSquare_exponential_moment μ hE hE₀ hC' hc₀ hγ
    (hγg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))) ht
  have hγ12 : γ ≤ (12 * C)⁻¹ :=
    hγg.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq : (12 : ℝ) ≤ (C * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos hC₀ hγ)]
    have hh := (le_div_iff₀ (show 0 < 12 * C by positivity)).1
      (show γ ≤ 1 / (12 * C) by simpa only [one_div] using hγ12)
    linarith only [hh, show 12 * (C * γ) = γ * (12 * C) by ring]
  let Z (ω : ℤ → ShellField d) := ENNReal.ofReal (E ω) ^ (6 : ℕ)
  have hZm : Measurable Z := hE.ennreal_ofReal.pow_const _
  have hz12 : (∫⁻ ω, Z ω ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (m ^ 2) := by
    simp only [Z, ENNReal.rpow_two, ← pow_mul, Nat.reduceMul]
    have h12 := hmoment 12 (by norm_num) hq
    change (∫⁻ ω, ENNReal.ofReal (E ω) ^ (12 : ℝ) ∂μ) ≤
      ENNReal.ofReal (A * Real.sqrt (12 * γ)) ^ (12 : ℝ) at h12
    simp only [ENNReal.rpow_ofNat] at h12
    refine h12.trans ?_
    rw [← ENNReal.ofReal_pow (by dsimp only [A]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [m]
    rw [← pow_mul]
    gcongr
    nlinarith only [hγ₁]
  have hholder (S : Set (ℤ → ShellField d)) (hS : MeasurableSet S) :
      (∫⁻ ω, S.indicator Z ω ∂μ) ≤ ENNReal.ofReal m * (μ S) ^ (1 / 2 : ℝ) := by
    let I := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hI : Measurable I := measurable_const.indicator hS
    have hsq (ω : ℤ → ShellField d) : Z ω * I ω = S.indicator Z ω ∧ I ω ^ (2 : ℝ) = I ω := by
      by_cases hw : ω ∈ S <;> simp [I, hw]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (show (2 : ℝ).HolderConjugate 2 from by constructor <;> norm_num) hZm.aemeasurable hI.aemeasurable
    simp_rw [Pi.mul_apply, fun ω ↦ (hsq ω).1, fun ω ↦ (hsq ω).2] at h
    rw [show (∫⁻ ω, I ω ∂μ) = μ S from lintegral_indicator_one hS] at h
    refine h.trans (mul_le_mul_left ?_ _)
    refine (ENNReal.rpow_le_rpow hz12 (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hm₀]
  refine ⟨hE, ⟨hmgf.1, hmgf.2.trans hB⟩, ?_⟩
  let S : Set (ℤ → ShellField d) := {ω | 1 < E ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hE
  have hsmall : μ S ≤ ENNReal.ofReal (2 * C' * Real.exp (-(c ^ 2 / γ))) := by
    have he := ht 1 one_pos
    simp only [one_pow, Real.one_rpow, mul_one] at he
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc₁' : c ^ 2 ≤ c := by nlinarith only [hc₀.le, hc₁]
    have hce : c ^ 2 / γ ≤ c * Real.exp (c / γ) := by
      rw [sq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (c / γ)]) hc₀.le
    rw [two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right hc₁' hγ.le))) (zero_le_one.trans hC'))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hce)) (zero_le_one.trans hC'))
  change (∫⁻ ω, S.indicator Z ω ∂μ) ≤ _
  refine (hholder S hs).trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hsmall (by norm_num)) _).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * C' * Real.exp (-(c ^ 2 / γ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul hm₀]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * C') (Real.exp_pos _).le,
    ← Real.sqrt_eq_rpow, ← Real.exp_mul, show -(c ^ 2 / γ) * (1 / 2) = -(a / γ) by dsimp only [a]; ring,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hBM (Real.exp_pos _).le

end QuenchedIntermittency
