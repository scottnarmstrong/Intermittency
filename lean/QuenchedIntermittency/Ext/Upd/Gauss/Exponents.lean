module

public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import QuenchedIntermittency.Ext.Flat.AllScales
import IntermittentField.Block.Factors.Scales

/-! # The exponents of every slope

Corollary 3.8(a), `sections/01-statements.tex:203`. The all-scale theorem supplies positive
central-ninth mass in every slope, which removes the active-slope condition from Theorem 3.3. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Flat

/-- Part (a) from Theorem 3.3, with its threshold chosen below a prescribed positive bound.
The exponent window coefficient is at most one, and the window contains order two. -/
theorem qiupd_every_slope_exponents_of (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hT33 : haveI : NeZero d := ⟨by omega⟩
      ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
            Tendsto (fun k : ℕ ↦
                ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                  ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                  vecDot ξ (matVecMul
                    (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                        (-((k : ℤ) + 2)))).toReal)⁻¹ •
                      μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                  ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal))) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ γq ≤ Γ ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      2 ≤ pflat ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                vecDot ξ (matVecMul
                  (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                      (-((k : ℤ) + 2)))).toReal)⁻¹ •
                    μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γE, cE, hγE, hcE, HE⟩ := hT33
  obtain ⟨γN, hγN, HN⟩ := qinoflat_ae_all_scales_energy_support d hd cstar hcstar
  let cflat := min cE 1
  have hcflat : 0 < cflat := lt_min hcE one_pos
  obtain ⟨γW, hγW, HW⟩ := bkfac_window hκ.1 hcflat
  refine ⟨min Γ (min γE (min γN γW)), cflat,
    lt_min hΓ (lt_min hγE (lt_min hγN hγW)), min_le_left _ _,
    hcflat, min_le_right _ _, ?_⟩
  intro γ hγ hsmall h pflat
  simp only [le_min_iff] at hsmall
  refine ⟨HW γ hγ hsmall.2.2.2, fun M hM hrot hlaw μ hμ ↦ ?_⟩
  obtain ⟨hξ, hδ, hE⟩ := HE γ hγ hsmall.2.1 M hM hrot
  obtain ⟨hex, hscales⟩ := HN γ hγ hsmall.2.2.1 M hM hrot hlaw
  let μs (m : ℤ) := if m = 0 then μ else Classical.choose (hex m)
  have hμs (m : ℤ) : IsEnergyMeasure M m (μs m) := by
    by_cases hm : m = 0
    · subst m
      simpa [μs] using hμ
    · simpa [μs, hm] using Classical.choose_spec (hex m)
  have hh : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hpflat : pflat ≤ cE * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (mul_nonneg hγ.le (by
        change (0 : ℝ) ≤ (blockLength κ γ : ℝ)
        exact_mod_cast hh)) _)
  refine ⟨fun p hp hp' ↦ hξ p hp (hp'.trans hpflat),
    fun q hq hq' ↦ hδ q hq (hq'.trans (div_le_div_of_nonneg_right hpflat (by norm_num))), ?_⟩
  filter_upwards [hE μ hμ, hscales μs hμs] with ω hw hω p q hp hp' hq hq' ξ hξn
  have hne : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξn
  let V : TopologicalSpace.Opens (Vec d) := ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩
  have hsub : (V : Set (Vec d)) ⊆ cube 0 (0 - 2) := by simp [V]
  have hpos := ((hω 0 ξ hne).2 V (cube_isDomain 0 (-2)).2.2 hsub).2.2.1
  exact hw p q hp (hp'.trans hpflat) hq
    (hq'.trans (div_le_div_of_nonneg_right hpflat (by norm_num))) ξ hξn (by simpa [μs, V] using hpos)

end QuenchedIntermittency.Flat
