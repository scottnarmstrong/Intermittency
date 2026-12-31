module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import QuenchedIntermittency.Ext.Flat.AllScales
import QuenchedIntermittency.Flat.Every.RateTwo
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.quenched_exponents

/-! # The order-two rate in every slope

Corollary 3.8(b), `sections/01-statements.tex:204–209`. The all-scale theorem supplies positive
central-ninth mass in every slope, and *The intermittent field*'s quenched order-two limit then
applies without an active-slope condition. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Flat

/-- Part (b), with its threshold chosen below a prescribed positive bound: almost surely, for every
unit slope, the second-moment rate is `γ` and the lower rate of order `p ≥ 2` is at least
`p * γ / 2`. -/
theorem qiupd_every_slope_rate_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB : ℝ, 0 < γB ∧ γB ≤ Γ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
        Tendsto (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
        ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γN, hγN, HN⟩ := qinoflat_ae_all_scales_energy_support d hd cstar hcstar
  obtain ⟨γB, _, hγB, _, HB⟩ := quenched_exponents d hd cstar hcstar κ hκ
  refine ⟨min Γ (min γN γB), lt_min hΓ (lt_min hγN hγB), min_le_left _ _, ?_⟩
  intro γ hγ hsmall M hM hrot hlaw
  simp only [le_min_iff] at hsmall
  obtain ⟨hex, hscales⟩ := HN γ hγ hsmall.2.1 M hM hrot hlaw
  choose μ hμ using hex
  obtain ⟨e', he'⟩ := exexist_unit_vec d hd
  obtain ⟨-, -, -, -, -, hrate⟩ := (HB γ hγ hsmall.2.2).2 M hM hrot (μ 0) (hμ 0) e' he'
  filter_upwards [hrate, hscales μ hμ] with ω hr hω ξ hξ p hp
  have hne : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  have hpos := ((hω 0 ξ hne).2 ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩
    (cube_isDomain 0 (-2)).2.2 (by simp)).2.2.1
  exact qievery_rate_two_core hγ ξ ω p hp ((hr ξ hξ).2 hpos)

end QuenchedIntermittency.Flat
