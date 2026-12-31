module

import ScalarMultifractal.Provider.increments_every_direction_of_AN
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

/-! # `increments_every_direction_of_AN`

Source: *The multifractal structure*, `sections/02-results.tex:243-245`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Corollary 3.19 (`02-results.tex:243–245`). `γ_dir` and `c_♭` are existential constants of the data (those
of Theorem 3.18). For `γ ≤ γ_dir` and a law with the property (AN) or a Gaussian component of some strength
`c_G > 0`: almost surely (the energy measure is used inside the proof) the limit of Theorem 3.18 holds for all
`p ∈ [2, p_♭]` and all `ξ, v ∈ 𝕊^{d−1}`. -/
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
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) :=
  by exact ScalarMultifractal.Provider.increments_every_direction_of_AN d hd cstar hcstar κ hκ

end

end ScalarMultifractal
