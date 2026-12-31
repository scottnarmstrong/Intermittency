module

import QuenchedIntermittency.Provider.top_shells_analytic_response
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Inviscid.Balance.Event.Defs
public import QuenchedIntermittency.Frozen.Defs.Flat_instCompleteSpaceSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolder
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatD_Z
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_ball
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum

/-! # `top_shells_analytic_response`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-59`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On)
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- Proposition 9.2(a),(b): the moment bound and the analytic response on a full-measure
reference event, with one subsequence serving every perturbation. -/
theorem top_shells_analytic_response (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (γA Creg C1 : ℝ) (kC : ℕ) (varsigma : ℝ),
      0 < γA ∧ 1 ≤ Creg ∧ 2 ≤ C1 ∧ 11 ≤ kC ∧ varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ C₀ : ℝ,
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
      ∀ S : Set (Fin d → Flat.qiLittleHolder d), S.Countable →
        S ⊆ Flat.qiflatS1_ball d → Flat.qiflatS1_ball d ⊆ closure S →
        ∃ σ₀ : {v : ℝ // 0 < v},
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦
            AnomalousScaling.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0)
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 σ₀.1) ∧
          let ν := ivbalNu σ₀
          let hP := ivbridge_shellLaw M hM hcstar.1
          let α := ivpre_alpha Creg γ
          let Z := fun L n ↦ Flat.qiflatD_Z M hP (ν n) C1 α varsigma kC L S
          let Mlow := fun L ω ↦ liminf (fun n ↦ Z L n ω) atTop
          let D := cube (0 : Vec d) 0
          (∀ L, (∀ i, Measurable (Z L i)) ∧ Measurable (Mlow L) ∧
            (⨆ i, ∫⁻ ω, Z L i ω ∂M.P.toMeasure) ≤ ENNReal.ofReal C₀ ∧
            (∫⁻ ω, Mlow L ω ∂M.P.toMeasure) ≤ ENNReal.ofReal C₀) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ω ∈ SpontaneousStochasticity.OmegaReg d γ ∧
          ∀ (L : ℕ), Mlow L ω < ⊤ → ∀ (lam : ℝ) (j : ℕ → ℕ),
            Mlow L ω < ENNReal.ofReal lam → StrictMono j →
            (∀ k, Z L (j k) ω ≤ ENNReal.ofReal lam) →
            ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Φ : SkewC2 d → PiLp 1 (fun _ : Fin d ↦ Flat.qiLittleHolder d))
              (w : ℕ → SkewC2 d → Fin d → Flat.qiLittleHolder d),
              IsRealAnalytic Φ ∧
              (∀ k h, let a := fun x ↦ coeffField (ν (j (φ k))).1 0 ω x + (extendCube h.1.1 x : Mat d)
                ∃ ha : IsUniformlyElliptic D a, ∀ i,
                  (fun x ↦ w k h i (Flat.qiflatS1_clamp x)) =ᵐ[volume.restrict D]
                    TwoLevel.solutionFun D (cube_isDomain 0 0) a ha (basisVec i) 0) ∧
              (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ h i))) ∧
              (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
                ω' ∈ SpontaneousStochasticity.OmegaReg d γ →
                (∀ x : Flat.qiholder_Dbar d,
                  h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
                (∀ i, IsInviscidLimit 0 (basisVec i) ω' (inviscidSolution 0 (basisVec i) ω')) →
                  ∀ i (x : Flat.qiholder_Dbar d), Φ h i x = inviscidSolution 0 (basisVec i) ω' x) ∧
              ∑ i, eLpNorm (fun x ↦ Φ (-topShellSum L ω) i (Flat.qiflatS1_clamp x) - x i) 2
                (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ))) :=
  by exact QuenchedIntermittency.Provider.top_shells_analytic_response d hd cstar hcstar

end

end QuenchedIntermittency
