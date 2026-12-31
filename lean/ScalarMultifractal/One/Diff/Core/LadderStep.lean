module

public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Diff.Core.Ladder
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.One.Diff.Core.LadderTail
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The trace on the events of the ladder (Section 14.2, Steps 4 and 6)

Source: `sections/14b-one.tex:516-529`. On the event that the rungs `0, …, j - 1` are bad and the rung `j` is
good, the trace of `z + □_{i_j}` is compared with the trace of the annulus around it, conditionally given
`𝒢_j`, and the bad rungs give the factor `e^{-Gj}`. If only `H̃_j ≤ K_h` is known at the last rung, the
Cauchy-Schwarz inequality gives the factor `e^{-Gj/2}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

theorem ladderSigma_le (M : ABKModel d) (d₁ : ℕ) (z : Vec d) (i : ℤ) :
    ladderSigma M d₁ z i ≤ completedSigma M :=
  exterior_le_completedSigma M _ _

/-- A factor `1_D` independent of `𝒢` comes out of an integral with a conditional mean given `𝒢`. -/
private theorem lintegral_le_of_indep {Ω : Type*} {𝒢 𝒟 m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ m₀) (h𝒟 : 𝒟 ≤ m₀) (hind : Indep 𝒢 𝒟 P) {D : Set Ω}
    (hD : MeasurableSet[𝒟] D) {W V X : Ω → ℝ≥0∞} (hW : Measurable[𝒢] W) (hV : AEMeasurable V P)
    {κ r : ℝ≥0∞} (hκ : κ ≠ ∞) (hr : P D ≤ r)
    (hX : ∀ᵐ ω ∂P, X ω ≤ κ * (W ω * condLExp 𝒢 P V ω * D.indicator 1 ω)) :
    ∫⁻ ω, X ω ∂P ≤ κ * r * ∫⁻ ω, W ω * V ω ∂P := by
  have h0 : Measurable[𝒟] (D.indicator (1 : Ω → ℝ≥0∞)) := by
    let : MeasurableSpace Ω := 𝒟
    exact measurable_one.indicator hD
  have h1 : ∫⁻ ω, W ω * condLExp 𝒢 P V ω * D.indicator 1 ω ∂P =
      (∫⁻ ω, W ω * condLExp 𝒢 P V ω ∂P) * ∫⁻ ω, D.indicator 1 ω ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝒢 h𝒟 hind
      (hW.mul (measurable_condLExp _ _ _)) h0
  have h2 : ∫⁻ ω, W ω * condLExp 𝒢 P V ω ∂P = ∫⁻ ω, W ω * V ω ∂P := by
    rw [← lintegral_congr_ae (Weighted.wtCondLExp_mul_of_measurable h𝒢 hW hV), lintegral_condLExp h𝒢]
  refine (lintegral_mono_ae hX).trans ?_
  rw [lintegral_const_mul' _ _ hκ, h1, h2, lintegral_indicator_one (h𝒟 _ hD), mul_assoc, mul_comm r]
  gcongr

/-- The Cauchy-Schwarz inequality on an event. -/
theorem lintegral_indicator_mul_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {D : Set Ω} (hD : MeasurableSet D) {V : Ω → ℝ≥0∞} (hV : AEMeasurable V P) :
    ∫⁻ ω, D.indicator 1 ω * V ω ∂P ≤ P D ^ (1 / 2 : ℝ) * (∫⁻ ω, V ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (f := D.indicator 1) (measurable_one.indicator hD).aemeasurable hV
  have h2 (ω) : D.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) = D.indicator 1 ω := by
    by_cases h : ω ∈ D <;> simp [h]
  simpa only [Pi.mul_apply, h2, lintegral_indicator_one hD, ENNReal.rpow_two] using h1

/-- **The ladder for the trace**: the two bounds of Step 6 for the events of the ladder. -/
theorem exists_ladder_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → ∃ c G₀ C : ℝ, 0 < c ∧ 0 < G₀ ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (z : Vec d) (l : ℤ) (j : ℕ), rung l d₁ j ≤ 2 → ∀ Ke Kh G : ℝ, 0 ≤ Kh → G₀ ≤ G →
      G ≤ c * Real.sqrt Ke → G ≤ c * Kh ^ 2 →
      (cube z (rung l d₁ j + 2) ⊆ cube 0 0 → ∀ W : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[ladderSigma M d₁ z (rung l d₁ j)] W →
        ∫⁻ ω, W ω * {ω | ω ∈ goodRung M γ d₁ z Ke Kh (rung l d₁ j) ∧
            ∀ m < j, ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)}.indicator 1 ω *
              viscousMeasure M ω none (cube z (rung l d₁ j)) ∂completedLaw M ≤
          ENNReal.ofReal (C * (1 + Ke + Kh) ^ 12 * Real.exp (-(G * j))) *
            ∫⁻ ω, W ω * viscousMeasure M ω none (exreplAnnulus z (rung l d₁ j)) ∂completedLaw M) ∧
      ∀ S : Set (ℤ → ShellField d), (∀ ω ∈ S, ladderShell γ d₁ z (rung l d₁ j) ω ≤ Kh) →
        ∫⁻ ω, {ω | ω ∈ S ∧ ∀ m < j, ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)}.indicator 1 ω *
            viscousMeasure M ω none (cube 0 0) ∂completedLaw M ≤
          ENNReal.ofReal (Real.exp (-(G * j / 2))) *
            (∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M) ^ (1 / 2 : ℝ) := by
  obtain ⟨γ₁, hγ₁, HD⟩ := exists_ladder_event d hcstar
  obtain ⟨γ₂, hγ₂, HZ⟩ := exists_goodRung_error_le d hd hcstar
  obtain ⟨C₁, hC₁, HA⟩ := exists_ae_viscousMeasure_le d hd
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ ↦ ?_⟩
  have hd2 : 2 ≤ d₁ := le_trans (by unfold separationDepth; lia) hd₁
  obtain ⟨c, G₀, hc, hG₀, HD⟩ := HD d₁ hd₁
  obtain ⟨C₂, hC₂, HZ⟩ := HZ d₁ hd2
  refine ⟨c, G₀, max 1 (C₁ * C₂ ^ 4), hc, hG₀, le_max_left _ _,
    fun γ M hM hrot hγ z l j hj Ke Kh G hKh hG hGe hGh ↦ ?_⟩
  obtain ⟨D, hDm, hDP, hD⟩ := HD γ M hM hrot (hγ.trans (min_le_left _ _)) z l j (hj.trans (by exact_mod_cast hd2))
    Ke Kh G hKh hG hGe hGh
  have hDm' := sigmaLE_le_completedSigma M _ _ _ hDm
  refine ⟨fun hsub W hW ↦ ?_, fun S hS ↦ ?_⟩
  · set i := rung l d₁ j
    set 𝒢 := ladderSigma M d₁ z i with h𝒢
    have h𝒢' : 𝒢 ≤ completedSigma M := ladderSigma_le M d₁ z i
    set V : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ viscousMeasure M ω none (exreplAnnulus z i)
    set B := goodRung M γ d₁ z Ke Kh i
    have hVm : AEMeasurable V (completedLaw M) := (measurable_viscousMeasure M (isOpen_exreplAnnulus z i).measurableSet
      ((exreplAnnulus_subset z i).trans hsub)).aemeasurable
    have hWB : Measurable[𝒢] fun ω ↦ W ω * B.indicator 1 ω :=
      hW.mul (measurable_one.indicator (measurableSet_goodRung M γ z Ke Kh i))
    set κ : ℝ := max 1 (C₁ * C₂ ^ 4) * (1 + Ke + Kh) ^ 12 with hκ
    have hp : 0 ≤ (1 + Ke + Kh) ^ 12 := by positivity
    have hκ0 : 0 ≤ κ := by positivity
    refine (lintegral_le_of_indep h𝒢' (sigmaLE_le_completedSigma M _ _)
      (indep_ladderSigma M hM.2.2 z l hd₁ j) hDm hWB hVm ENNReal.ofReal_ne_top hDP
      (κ := ENNReal.ofReal κ) ?_).trans ?_
    · filter_upwards [HA M z i (i - d₁) hsub] with ω hω
      by_cases hb : ω ∈ B ∧ ∀ m < j, ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)
      · have hωD : ω ∈ D := hD ω hb.1.2 hb.2
        have h1 := HZ γ M hM (hγ.trans (min_le_right _ _)) z i hj Ke Kh ω hb.1
        rw [Set.indicator_of_mem (show ω ∈ {ω | ω ∈ B ∧ ∀ m < j,
          ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)} from hb), Set.indicator_of_mem hωD,
          Set.indicator_of_mem hb.1, Pi.one_apply, mul_one, mul_one, mul_left_comm]
        refine mul_le_mul_right (hω.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
        have h0 := zero_le_one.trans (qiresampleZ_one_le M (i - 2) 0
          (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) ω)
        calc _ ≤ C₁ * (C₂ * (1 + Ke + Kh) ^ 3) ^ 4 := by gcongr
          _ = C₁ * C₂ ^ 4 * (1 + Ke + Kh) ^ 12 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ω ∈ B ∧ ∀ m < j,
          ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)} from hb), mul_zero, zero_mul]
        exact zero_le
    · rw [← ENNReal.ofReal_mul hκ0]
      refine mul_le_mul_right (lintegral_mono fun ω ↦ mul_le_mul_left (mul_le_of_le_one_right' ?_) _) _
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le) ω
  · refine (lintegral_mono fun ω ↦ mul_le_mul_left (Set.indicator_le_indicator_of_subset
      (fun ω hω ↦ hD ω (hS ω hω.1) hω.2) (fun _ ↦ zero_le) ω) _).trans
      ((lintegral_indicator_mul_le hDm' (measurable_viscousMeasure M (measurableSet_cube _ _)
        subset_rfl).aemeasurable).trans (mul_le_mul_left ?_ _))
    refine (ENNReal.rpow_le_rpow hDP (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring

end ScalarMultifractal.One.Diff.Core
