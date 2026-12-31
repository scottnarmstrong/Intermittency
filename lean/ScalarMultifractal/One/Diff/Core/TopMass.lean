module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Diff.Moments.Constants
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Joining.Chain.Event
import QuenchedIntermittency.Moments.Window.Resample.Gauss
import ScalarMultifractal.One.Diff.Core.LadderStep
import ScalarMultifractal.One.Diff.Core.RungSum
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Diff.Moments.Observable

/-! # The mean trace on `G_top` (Section 14.2, Step 4)

Source: `sections/14b-one.tex:468-471`, (e.dif4.top): the event `G_top` has a small complement, so the mean
trace of `A_*` on it is bounded below. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The probability of the complement of `G_top`. -/
theorem exists_topEvent_compl_le (d : ℕ) (d₁ C₀ : ℕ) (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ABKModel d), M.gamma ≤ 1 / 4 → ∀ c₂ : ℝ, 0 < c₂ → ∀ r m : ℕ,
      M.P.toMeasure (topEvent M.gamma c₂ d₁ C₀ r m)ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(c * m / c₂))) := by
  obtain ⟨c, hc, -, H⟩ := QuenchedIntermittency.Moments.qiresample_psi_exp_le (d := d)
    (C₀ := Real.sqrt d * (3 : ℝ) ^ (d₁ + C₀ + 3)) (by positivity)
  refine ⟨c / 40, by positivity, fun M hγ c₂ hc₂ r m ↦ ?_⟩
  have htop := ((eq_topScale_iff (d₁ := d₁) (r := r) hC₀ _).1 rfl).1
  have h1 := H M hγ (topScale d₁ C₀ r - d₁) 0 (cube 0 0) fun y hy z hz ↦ by
    refine (vecNorm_sub_le_of_mem_cube 0 0 hy hz).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; lia)
  have h2 : (shellThreshold c₂ m) ^ 2 = m / (40 * c₂) := Real.sq_sqrt (by positivity)
  have hm : AEMeasurable (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
      (Real.exp (c * exprojShellPsi M.gamma (cube 0 0) (topScale d₁ C₀ r - d₁) 0 ω ^ 2))) M.P.toMeasure := by
    have h3 := (measurable_exprojShellPsi M M.gamma (cube_isDomain (0 : Vec d) 0).2.1 (topScale d₁ C₀ r - d₁) 0).mono
      (le_sup_left.trans (exterior_le_completedSigma M _ (cube 0 0))) le_rfl
    refine (((NullMeasurable.aemeasurable (μ := M.P.toMeasure) h3).pow_const 2).const_mul c).exp.ennreal_ofReal
  have h3 := (mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (c * shellThreshold c₂ m ^ 2)))).trans h1
  have h4 : (topEvent M.gamma c₂ d₁ C₀ r m)ᶜ ⊆ {ω : ℤ → ShellField d |
      ENNReal.ofReal (Real.exp (c * shellThreshold c₂ m ^ 2)) ≤ ENNReal.ofReal
        (Real.exp (c * exprojShellPsi M.gamma (cube 0 0) (topScale d₁ C₀ r - d₁) 0 ω ^ 2))} := fun ω hω ↦ by
    have h5 : shellThreshold c₂ m < topShellSum M.gamma d₁ C₀ r ω := not_le.1 hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le))
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h5.le 2
  refine (measure_mono h4).trans ?_
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    (.inl ENNReal.ofReal_ne_top)] at h3
  refine h3.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, h2]
  congr 4
  field_simp

/-- **(e.dif4.top)**, together with the second moment of the trace of `D`. -/
theorem exists_top_mass (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ cA C₂ γ₀ : ℝ, 0 < cA ∧ 0 ≤ C₂ ∧ 0 < γ₀ ∧ ∀ d₁ C₀ : ℕ, 0 < C₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ M₀ : ℕ,
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂ ∧
      ∀ r m : ℕ, M₀ ≤ m → ENNReal.ofReal cA ≤ ∫⁻ ω, (topEvent γ c₂ d₁ C₀ r m).indicator 1 ω *
        viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M := by
  obtain ⟨cA, γ₀, C₂, hcA, hγ₀, hC₂, H⟩ := exists_trace_moments d hd cstar hcstar
  refine ⟨cA / 2, C₂.toReal, min γ₀ (1 / 4), by positivity, ENNReal.toReal_nonneg, by positivity,
    fun d₁ C₀ hC₀ c₂ hc₂ ↦ ?_⟩
  obtain ⟨c, hc, HE⟩ := exists_topEvent_compl_le d d₁ C₀ hC₀
  set C := C₂.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨⌈2 * C * c₂ / (c * (cA / 2) ^ 2)⌉₊ + 1, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  have hτ {E : Set (Vec d)} (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :=
    measurable_viscousMeasure M hE hED
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  have hnull {E : Set (Vec d)} (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :
      AEMeasurable (fun ω ↦ viscousMeasure M ω none E) M.P.toMeasure :=
    NullMeasurable.aemeasurable (measurable_viscousMeasure M hE hED)
  rw [← SecondOrder.so_lintegral_completedLaw M ((hnull (measurableSet_cube _ _) subset_rfl).pow_const 2)] at h2
  rw [← SecondOrder.so_lintegral_completedLaw M (hnull (measurableSet_cube _ _) hAD)] at h1
  have h2' : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C := by
    rwa [ENNReal.ofReal_toReal hC₂]
  refine ⟨h2', fun r m hm ↦ ?_⟩
  set E := topEvent (d := d) γ c₂ d₁ C₀ r m
  have hE : MeasurableSet[completedSigma M] E :=
    ladderSigma_le M d₁ 0 (topScale d₁ C₀ r) _ (measurableSet_topEvent M γ c₂ C₀ r m 0 le_rfl)
  have hPE : completedLaw M Eᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(c * m / c₂))) := by
    have h3 := HE M (by rw [hM.1]; exact hle.trans (min_le_right _ _)) c₂ hc₂ r m
    rw [hM.1] at h3
    exact h3
  have h4 : 2 * Real.exp (-(c * m / c₂)) * C ≤ (cA / 2) ^ 2 := by
    have h5 : 2 * C * c₂ / (c * (cA / 2) ^ 2) ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
    have h6 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos _).trans_le hm
    have h7 : c * m / c₂ ≤ Real.exp (c * m / c₂) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity)] at h5
    rw [Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [mul_div_assoc', le_div_iff₀ hc₂]
    linarith
  have h5 : ∫⁻ ω, Eᶜ.indicator 1 ω * viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M ≤
      ENNReal.ofReal (cA / 2) := by
    refine (lintegral_mono fun ω ↦ mul_le_mul_right (measure_mono hAD) _).trans
      ((lintegral_indicator_mul_le hE.compl (hτ (measurableSet_cube _ _) subset_rfl).aemeasurable).trans ?_)
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hPE (by norm_num)) (ENNReal.rpow_le_rpow h2' (by norm_num))).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, h4⟩)
  have h6 : ∫⁻ ω, viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M =
      ∫⁻ ω, E.indicator 1 ω * viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M +
        ∫⁻ ω, Eᶜ.indicator 1 ω * viscousMeasure M ω none (cube 0 (-2)) ∂completedLaw M := by
    rw [← lintegral_add_left ?_]
    · refine lintegral_congr fun ω ↦ ?_
      by_cases h : ω ∈ E <;> simp [h]
    · refine Measurable.mul ?_ (hτ (measurableSet_cube _ _) hAD)
      let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
      exact (measurable_one (α := ℝ≥0∞)).indicator hE
  rw [h6] at h1
  have h7 : ENNReal.ofReal (cA / 2) + ENNReal.ofReal (cA / 2) ≤ _ :=
    ((ENNReal.ofReal_add (by positivity) (by positivity)).symm.trans (by rw [add_halves])).trans_le
      (h1.trans (add_le_add_right h5 _))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h7

end ScalarMultifractal.One.Diff.Core
