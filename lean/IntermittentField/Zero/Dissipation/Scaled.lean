module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Zero.Comparison.Scale
import IntermittentField.Zero.Comparison.EnergyScale
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.Model.Core.Facts

/-! # Positivity and null faces of the energy measure at the outer scale `m` (09:6, 09:10)

`isEnergyMeasure_properties` holds at the outer scale `0`; the scaling relation of
`exists_isEnergyMeasure` (`μ_m(3^m E) = 3^{dm} μ_0(T_m ω; E)`, `T_m` preserving the law) carries it
to the outer scale `m`: almost surely `μ(F)` is positive semidefinite for every Borel `F`, and
`μ(∂Q) = 0` for every cube `Q ⊆ □_m`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

theorem zdiss_scaled_properties (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
      ∀ (c : Vec d) (n : ℤ), cube c n ⊆ cube 0 m →
        ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (cube c n)) = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨C, γ₂, -, hγ₂, H₂⟩ := IntermittentField.isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot m μ hμ ↦ ?_⟩
  have hc : 0 < cstar := hcstar.1
  obtain ⟨hex, hsc⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  obtain ⟨μ₀, hμ₀⟩ := hex 0
  have hscale := hsc μ₀ hμ₀ m μ hμ
  have hprop := H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ₀ hμ₀
  have hmp := Shell.measurePreserving_dilate (ivbridge_shellLaw M hM hc) m
  have h3m : (3 : ℝ) ^ m ≠ 0 := (zpow_pos (by norm_num) m).ne'
  have hcl : closure (cube (0 : Vec d) m) = (3 : ℝ) ^ m • closure (cube (0 : Vec d) 0) := by
    have := AnomalousScaling.Fresh.zero_cube_dilation (d := d) 0 m
    rw [zero_add] at this
    rw [this, closure_smul₀' h3m]
  refine ⟨?_, fun c n hQ ↦ ?_⟩
  · have hae := hmp.quasiMeasurePreserving.ae hprop.1
    filter_upwards [hscale, hae] with ω hs hp F hF
    rw [hμ.1 ω F hF]
    set F' := F ∩ closure (cube (0 : Vec d) m) with hF'
    set E := ((3 : ℝ) ^ m)⁻¹ • F' with hE
    have hEsub : E ⊆ closure (cube (0 : Vec d) 0) := by
      rintro _ ⟨y, hy, rfl⟩
      have := hy.2
      rw [hcl, Set.mem_smul_set_iff_inv_smul_mem₀ h3m] at this
      exact this
    have hEm : MeasurableSet E := (hF.inter isClosed_closure.measurableSet).const_smul₀ _
    have hFE : F' = (3 : ℝ) ^ m • E := by rw [hE, smul_inv_smul₀ h3m]
    rw [hFE, hs E hEm hEsub]
    exact (hp E hEm).smul (by positivity)
  · have hsub : cube (((3 : ℝ) ^ m)⁻¹ • c) (n - m) ⊆ cube 0 0 := zcomp_cube_sub hQ
    have hfr := (hprop.2.1 (((3 : ℝ) ^ m)⁻¹ • c) ((3 : ℝ) ^ (n - m) / 2) (by positivity)
      (by rw [← zcomp_cube_eq_ball]; exact hsub.trans subset_closure)).2
    rw [← zcomp_cube_eq_ball] at hfr
    have hae := hmp.quasiMeasurePreserving.ae hfr
    filter_upwards [hscale, hae] with ω hs hp
    set G := frontier (cube (((3 : ℝ) ^ m)⁻¹ • c) (n - m)) with hG
    have hGsub : G ⊆ closure (cube (0 : Vec d) 0) :=
      frontier_subset_closure.trans (closure_mono hsub)
    have hfe : frontier (cube c n) = (3 : ℝ) ^ m • G := by
      rw [← zcomp_smul_cube c n m, hG, ← Set.image_smul]
      exact ((Homeomorph.smulOfNeZero ((3 : ℝ) ^ m) h3m).image_frontier _).symm
    rw [hfe, hs G isClosed_frontier.measurableSet hGsub, hp, smul_zero]

end IntermittentField
