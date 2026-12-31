module

public import IntermittentField.Inviscid.PreA.Parameters
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import SpontaneousStochasticity.Exits3.ABKComparison

/-! # Finite moments of the affine energy factor -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem lintegral_posPart_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {σ A p : ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hp : 1 ≤ p)
    (htail : IsBigOWith μ (gammaSigma σ) Y A) :
    (∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ^ p ∂μ) ≤
      ENNReal.ofReal ((gammaMomentConst σ * p ^ σ⁻¹ * A) ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have he : (fun ω ↦ ENNReal.ofReal (max (Y ω) 0) ^ p) =
      fun ω ↦ ENNReal.ofReal (max (Y ω) 0 ^ p) := by
    funext ω
    exact ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp0
  rw [he]
  refine lintegral_rpow_le_of_isBigOWith_gammaSigma hσ hA hp (fun _ ↦ le_max_right _ _)
    (hY.max measurable_const).aemeasurable ?_
  intro t ht
  have hnonneg : 0 ≤ A * t := mul_nonneg hA.le (zero_le_one.trans ht)
  have heq : upperTailEvent (fun ω ↦ max (Y ω) 0) (A * t) = upperTailEvent Y (A * t) := by
    ext ω
    simp only [upperTailEvent, Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr hnonneg, or_false]
  rw [heq]
  exact htail ht

/-- Every real moment of the affine energy factor is bounded uniformly in viscosity
and shell model, for each fixed sufficiently small disorder exponent. -/
theorem ivpre_R_moments (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q : ℝ,
      ∃ B : ℝ≥0∞, B < ⊤ ∧
        ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ ν : {v : ℝ // 0 < v}, (∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ q ∂M.P.toMeasure) ≤ B := by
  obtain ⟨C, γ₀, hC, hγ₀, htail⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  refine ⟨min γ₀ (1 / 128), lt_min hγ₀.1 (by norm_num), ?_⟩
  intro γ hγ hsmall q
  let p := max 1 q
  have hp : 1 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let A₁ := C * (1 / 16 : ℝ)⁻¹ * Real.sqrt γ
  let A₂ := Real.exp (-1 / (C * γ))
  let B₁ := ENNReal.ofReal ((gammaMomentConst 2 * p ^ (2 : ℝ)⁻¹ * A₁) ^ p)
  let B₂ := ENNReal.ofReal ((gammaMomentConst (1 / 2) * p ^ ((1 / 2 : ℝ))⁻¹ * A₂) ^ p)
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 < A₂ := Real.exp_pos _
  refine ⟨5 ^ p * (1 + B₁ + B₂), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp0 (by norm_num))
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩,
      ENNReal.ofReal_lt_top⟩), ?_⟩
  intro M hM hrot ν
  let Mν := { M with nu := ν.1, nu_pos := ν.2 }
  have hs : (1 / 16 : ℝ) ∈ Set.Icc (8 * γ) 1 :=
    ⟨by linarith only [hsmall.trans (min_le_right γ₀ (1 / 128))], by norm_num⟩
  obtain ⟨Y, Z, hmY, hmZ, hdom, hY, hZ⟩ :=
    (htail γ Mν hM hrot (hsmall.trans (min_le_left _ _)) 0 _ hs 1 (one_mem _) 0).1
  let Ypos := fun ω ↦ ENNReal.ofReal (max (Y ω) 0)
  let Zpos := fun ω ↦ ENNReal.ofReal (max (Z ω) 0)
  have hy : (∫⁻ ω, Ypos ω ^ p ∂M.P.toMeasure) ≤ B₁ :=
    lintegral_posPart_le hmY (by norm_num) hA₁ hp hY
  have hz : (∫⁻ ω, Zpos ω ^ p ∂M.P.toMeasure) ≤ B₂ :=
    lintegral_posPart_le hmZ (by norm_num) hA₂ hp hZ
  calc
    _ ≤ ∫⁻ ω, 5 ^ p * (1 + Ypos ω ^ p + Zpos ω ^ p) ∂M.P.toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with ω hω
      let S := max 1 (max (Y ω) (Z ω))
      have hS : 1 ≤ S := le_max_left _ _
      have hR : ivpre_R M ν ω ≤ 5 * S := by
        have hYle : Y ω ≤ S := (le_max_left _ _).trans (le_max_right _ _)
        have hZle : Z ω ≤ S := (le_max_right _ _).trans (le_max_right _ _)
        change 1 + 2 * homogErrorS (1 / 16) 1 0 0 (coeffField Mν.nu 0 ω).toFun
          (Annealed.sigmaBar Mν 0) ≤ _
        linarith only [hω, hS, hYle, hZle]
      have hSbound : ENNReal.ofReal S ^ p ≤ 1 + Ypos ω ^ p + Zpos ω ^ p := by
        rcases le_total (max (Y ω) (Z ω)) 1 with h | h
        · rw [show S = 1 from max_eq_left h, ENNReal.ofReal_one, ENNReal.one_rpow]
          exact (le_self_add).trans (le_self_add)
        · rcases le_total (Y ω) (Z ω) with hl | hl
          · have hZ₁ : 1 ≤ Z ω := by simpa only [max_eq_right hl] using h
            have he : S = max (Z ω) 0 := by
              dsimp only [S]
              rw [max_eq_right hl, max_eq_right hZ₁, max_eq_left (zero_le_one.trans hZ₁)]
            rw [he]
            exact le_add_self
          · have hY₁ : 1 ≤ Y ω := by simpa only [max_eq_left hl] using h
            have he : S = max (Y ω) 0 := by
              dsimp only [S]
              rw [max_eq_left hl, max_eq_right hY₁, max_eq_left (zero_le_one.trans hY₁)]
            rw [he]
            exact (le_add_self : Ypos ω ^ p ≤ 1 + Ypos ω ^ p).trans (le_self_add)
      calc
        _ ≤ ENNReal.ofReal (ivpre_R M ν ω) ^ p :=
          ENNReal.rpow_le_rpow_of_exponent_le
            (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (ivpre_one_le_R M ν ω))
            (le_max_right _ _)
        _ ≤ ENNReal.ofReal (5 * S) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hR) hp0
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.mul_rpow_of_nonneg _ _ hp0]
          norm_num only [ENNReal.ofReal_ofNat]
          exact mul_le_mul_right hSbound _
    _ ≤ _ := by
      have hymeas : Measurable (fun ω ↦ Ypos ω ^ p) :=
        ((hmY.max measurable_const).ennreal_ofReal).pow_const p
      have hzmeas : Measurable (fun ω ↦ Zpos ω ^ p) :=
        ((hmZ.max measurable_const).ennreal_ofReal).pow_const p
      have hsum : Measurable (fun ω ↦ 1 + Ypos ω ^ p + Zpos ω ^ p) :=
        (measurable_const.add hymeas).add hzmeas
      have hsumY : Measurable (fun ω ↦ 1 + Ypos ω ^ p) := measurable_const.add hymeas
      rw [lintegral_const_mul _ hsum, lintegral_add_left hsumY,
        lintegral_add_left (f := fun _ ↦ 1) measurable_const,
        lintegral_const, measure_univ, mul_one]
      exact mul_le_mul_right (add_le_add (add_le_add_right hy _) hz) _

end IntermittentField
