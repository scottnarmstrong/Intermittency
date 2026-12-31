module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Exports.LagrangianP2QTail
import IntermittentField.Ext.Local.Tail
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # Moments of the one-cell prefactor

Lemma 10.7 (`sections/10-bounded.tex:102,108–112`). *The intermittent field*'s single-cube
centered-error tail gives all fixed moments of the two error factors. -/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.BoundsEaL
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Uniform moments of the two centered error factors with the powers used in the cell estimate. -/
theorem qAnnB_cellPrefactor_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (Cq : ℝ → ℝ) (γ₀ : ℝ), 0 < γ₀ ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (z : Vec d) (n m : ℤ), n + 2 ≤ m →
          let A := fun i ω ↦ 1 + homogErrorS (1 / 32) 1 z i
            (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z i m ω) (sigmaBar M i)
          let Z := fun ω ↦ A n ω * (A (n + 2) ω) ^ 2
          Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
            ∀ q : ℝ, 1 ≤ q → ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal (Cq q) := by
  obtain ⟨γ₀, hγ₀, htail⟩ := exlocal_tail_cube d hd hcstar
  obtain ⟨C, hC, htail⟩ := htail 1 le_rfl
  let L : ℝ := max 2 (2 + Real.log C)
  have hL : 0 < L := zero_lt_two.trans_le (le_max_left _ _)
  let D (r : ℝ) := C * (gammaMomentConst 1 * (6 * r) * L) ^ (6 : ℕ)
  refine ⟨fun q ↦ (D (2 * q) * D (4 * q) ^ 2) ^ q, γ₀, hγ₀, ?_⟩
  intro γ M hM hR hγ z n m hn A Z
  have hAm i : Measurable (A i) := (measurable_rootAdjustedError M.nu_pos (one_mem _)
    z i m (by norm_num) (Annealed.sigmaBar M i).2).const_add 1
  have hA1 i ω : 1 ≤ A i ω :=
    le_add_of_nonneg_right (homogErrorS_nonneg (by norm_num) ..)
  have hA0 i ω : 0 ≤ A i ω := zero_le_one.trans (hA1 i ω)
  have hZ1 ω : 1 ≤ Z ω := one_le_mul_of_one_le_of_one_le (hA1 n ω) (one_le_pow₀ (hA1 (n + 2) ω))
  refine ⟨(hAm n).mul ((hAm (n + 2)).pow_const 2), hZ1, ?_⟩
  have hmoment (i : ℤ) (hi : i ≤ m) (r : ℝ) (hr : 1 ≤ r) :
      ∫⁻ ω, ENNReal.ofReal (A i ω) ^ r ∂M.P.toMeasure ≤ ENNReal.ofReal (D r) ^ r := by
    let Y := fun ω ↦ (A i ω / C) ^ (1 / 6 : ℝ)
    have hYm : Measurable Y := ((hAm i).div_const C).pow_const _
    have hY0 ω : 0 ≤ Y ω := Real.rpow_nonneg (div_nonneg (hA0 i ω) hC.le) _
    have hrep ω : A i ω = C * Y ω ^ (6 : ℕ) := by
      dsimp [Y]
      rw [← Real.rpow_mul_natCast (div_nonneg (hA0 i ω) hC.le)]
      norm_num
      field_simp
    have hY : IsBigOWith M.P.toMeasure (gammaSigma 1) Y L := by
      rw [isBigOWith_gammaSigma_iff]
      intro t ht
      have hLt : 0 < L * t := mul_pos hL (zero_lt_one.trans_le ht)
      have hu : 1 ≤ L * t - 1 := by
        have h := mul_le_mul (le_max_left (2 : ℝ) (2 + Real.log C)) ht zero_le_one hL.le
        linarith only [h]
      have hshift ω : rootCutoffShift M.nu 1 z i m ω =
          volumeAverageMat (cube z i) (TwoLevel.shellBand ω i m) := by
        rw [rootCutoffShift, ite_eq_left hi, compare_rotCube_one]
        congr 1
        funext p
        rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω i m p, add_sub_cancel_left]
      have htail' : M.P.toMeasure {ω | C * (L * t) ^ 6 < A i ω} ≤
          ENNReal.ofReal (C * Real.exp (-(L * t - 1))) := by
        simpa only [one_mul, add_sub_cancel, A, hshift, sigmaBar] using htail γ M hM hR hγ hi z (L * t - 1) hu
      have hsub : upperTailEvent Y (L * t) ⊆ {ω | C * (L * t) ^ 6 < A i ω} := by
        intro ω hω
        rw [Set.mem_ofPred_eq, hrep ω]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hω hLt.le (by norm_num)) hC
      rw [measureReal_def]
      refine ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2
        ((measure_mono hsub).trans htail')).trans ?_
      rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_one, ← Real.exp_log hC, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk : 1 + Real.log C ≤ L - 1 := by
        have := le_max_right (2 : ℝ) (2 + Real.log C)
        linarith only [this]
      have hL1 : 0 ≤ L - 1 := by
        have := le_max_left (2 : ℝ) (2 + Real.log C)
        linarith only [this]
      have hh := hk.trans (le_mul_of_one_le_right hL1 ht)
      nlinarith only [hh]
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hr' : 1 ≤ 6 * r := by linarith
    have h := lintegral_rpow_le_of_isBigOWith_gammaSigma one_pos hL hr' hY0 hYm.aemeasurable hY
    have he (ω) : ENNReal.ofReal (A i ω) ^ r =
        ENNReal.ofReal C ^ r * ENNReal.ofReal (Y ω ^ (6 * r)) := by
      rw [hrep ω, ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hr0,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hY0 ω) 6) hr0,
        ← Real.rpow_natCast_mul (hY0 ω)]
      norm_num
    simp_rw [he]
    rw [lintegral_const_mul _ (hYm.pow_const _).ennreal_ofReal]
    refine (mul_le_mul_right h _).trans_eq ?_
    have hN : 0 ≤ gammaMomentConst 1 * (6 * r) * L :=
      mul_nonneg (mul_nonneg (gammaMomentConst_pos one_pos).le (by positivity)) hL.le
    simp only [inv_one, Real.rpow_one]
    dsimp only [D]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (pow_nonneg hN 6)) hr0,
      Real.mul_rpow hC.le (pow_nonneg hN 6), ← Real.rpow_natCast_mul hN,
      ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _),
      ENNReal.ofReal_rpow_of_nonneg hC.le hr0]
    norm_num
  intro q hq
  have hqn : 0 ≤ q := zero_le_one.trans hq
  have hY (ω) : ENNReal.ofReal ((A (n + 2) ω) ^ (2 : ℕ)) = ENNReal.ofReal (A (n + 2) ω) ^ (2 : ℕ) := by
    simp only [pow_two, ENNReal.ofReal_mul (hA0 _ _)]
  have hDy : 0 ≤ D (4 * q) := by dsimp [D]; positivity
  have htY : ∫⁻ ω, ENNReal.ofReal ((A (n + 2) ω) ^ (2 : ℕ)) ^ (2 * q) ∂M.P.toMeasure ≤
      ENNReal.ofReal (D (4 * q) ^ (2 : ℕ)) ^ (2 * q) := by
    simp_rw [hY, ← ENNReal.rpow_natCast_mul]
    rw [pow_two, ENNReal.ofReal_mul hDy, ← pow_two, ← ENNReal.rpow_natCast_mul]
    push_cast
    rw [show (2 : ℝ) * (2 * q) = 4 * q by ring]
    exact hmoment _ hn _ (by linarith)
  have h := lintegral_rpow_mul_le_of_moments (zero_lt_one.trans_le hq)
    (hAm n).ennreal_ofReal.aemeasurable ((hAm (n + 2)).pow_const 2).ennreal_ofReal.aemeasurable
    (by dsimp [D]; positivity) (hmoment n (by omega) _ (by linarith)) htY
  have hZ (ω) : ENNReal.ofReal (Z ω ^ q) =
      (ENNReal.ofReal (A n ω) * ENNReal.ofReal ((A (n + 2) ω) ^ (2 : ℕ))) ^ q := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hZ1 ω)) hqn]
    exact congrArg (· ^ q) (ENNReal.ofReal_mul (hA0 n ω))
  rw [lintegral_congr hZ, ← ENNReal.ofReal_rpow_of_nonneg
    (by dsimp [D]; positivity : 0 ≤ D (2 * q) * D (4 * q) ^ 2) hqn]
  exact h

end QuenchedIntermittency
