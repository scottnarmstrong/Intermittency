module

import QuenchedIntermittency.Provider.small_cube_energy_of_scale_separation
public import AnomalousScaling.Exports.Ellipticity
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth

/-! # `small_cube_energy_of_scale_separation`

Source: *Quenched intermittency*, `sections/05-lower.tex:5-10`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 7.1. Tail of the SS scale separation and almost-sure control of the energy on the
smaller cubes, simultaneously in the affine slope, centre and allowed depth. -/
theorem small_cube_energy_of_scale_separation (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (kC : ℕ) (C1 Creg γSS : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    let Cα := max Creg (Real.sqrt (2 * Creg))
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS → Cα * Real.sqrt γ ≤ 1 / 8 →
      let α := 1 - Cα * Real.sqrt γ
      ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
      ∀ (z : Vec d) (l : ℤ),
        let X := literalCutoffDepth (ivbridge_shellLaw M hM hcstar.1)
          ⟨M.nu, M.nu_pos⟩ C1 α kC l z
        (∀ j : ℤ, 0 ≤ j → M.P.toMeasure {ω | j ≤ (X ω : ℤ)} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * (j : ℝ))))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∀ x ∈ cube z (l - 1), ∀ j : ℤ, max (X ω : ℤ) 1 ≤ j →
          let a := coeffField M.nu l ω
          let grad := solutionGrad (cube z l) (cube_isDomain z l) a
            (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain z l).2.1) ξ 0
          let R := 1 + 2 * homogErrorS (1 / 16) 1 z l a (sigmaBar M l)
          IntegrableOn (fun y ↦ M.nu * vecNormSq (grad y)) (cube x (l - j)) ∧
          (∫ y in cube x (l - j), M.nu * vecNormSq (grad y)) ≤
            Creg ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) *
              (volume (cube (0 : Vec d) l)).toReal * sigmaBar M l * R ^ 2 * vecNormSq ξ :=
  by exact QuenchedIntermittency.Provider.small_cube_energy_of_scale_separation d hd cstar hcstar

end QuenchedIntermittency
