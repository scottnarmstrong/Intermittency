module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Second.Pass2.Integrate
import QuenchedIntermittency.Ext.Flat.AllScales
import ScalarMultifractal.Increments.Every.Main

/-! # The increments in every direction for laws with (AN) or a Gaussian component (Corollary 3.19)

Source: `sections/11-increments.tex`, proof of Corollary 3.19. By Theorem 3.7(c) of *Quenched intermittency* every
slope is active on one event of probability one, so that Theorem 3.18 applies to all slopes. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Corollary 3.19 (`02-results.tex:243–245`). `γ_dir` and `c_♭` are existential constants of the data (those of
Theorem 3.18). For `γ ≤ γ_dir` and a law with the property (AN) or a Gaussian component of some strength `c_G > 0`:
almost surely (the energy measure is used inside the proof) the limit of Theorem 3.18 holds for all `p ∈ [2, p_♭]` and
all `ξ, v ∈ 𝕊^{d−1}`. -/
theorem increments_every_direction_of_AN (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let R : Set ℝ := Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    ∃ γdir cflat : ℝ, 0 < γdir ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pflat, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p : ℝ) (hp : p ∈ Set.Icc 2 pflat) (ξ v : Sph),
        Tendsto (fun r : R ↦
            ENNReal.log (ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) ξ
              (radialDisplacement r.1 r.2 v) ω)) * (((Real.log r.1)⁻¹ : ℝ) : EReal))
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  intro Sph R rZero
  obtain ⟨γ₁, cflat, hγ₁, hcflat, H₁⟩ := Increments.exists_increment_limit d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := Flat.qinoflat_ae_all_scales_energy_support d hd cstar hcstar
  refine ⟨min γ₁ γ₂, cflat, lt_min hγ₁ hγ₂, hcflat, fun γ hγ hle ↦ ?_⟩
  intro pflat M hM hrot hlaw
  obtain ⟨ξe, hξe, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  obtain ⟨hex, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot hlaw
  choose μ hμ using hex
  refine ⟨ξe, hξe, ?_⟩
  filter_upwards [H₁ (μ 0) (hμ 0), H₂ μ hμ] with ω h₁ h₂ p hp ξ v
  refine h₁ p hp ξ v ?_
  have hξ : WithLp.ofLp ξ.1 ≠ 0 := fun h ↦ by
    have h' := extwo_vecNorm_sphere ξ
    rw [h] at h'
    simp [Book.Ch02.vecNorm] at h'
  have h0 : (0 : Vec d) ∈ cube 0 (-2) := by
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  exact ((h₂ 0 _ hξ).2 ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩ ⟨0, h0⟩ subset_rfl).2.2.1

end

end ScalarMultifractal.Provider
