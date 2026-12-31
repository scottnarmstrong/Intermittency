module

import LagrangianIntermittency.Provider.pathIncrement_martingale
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement

/-! # `pathIncrement_martingale`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:512-515`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.4(d) (`01-statements.tex:512–515`): for a unit vector `ξ`, `u = u_m[ξ]`, `T = T(□_m)` and
`𝖬`, `𝖬*`, `A` of `e.path.MA` (with AZ's Borel representative `solutionGrad` of `∇u`): `|𝖬| ≤ √d 3^m`; `𝖬` is
a martingale under `𝖯^x_ω` for every `x ∈ □_m`; for almost every `x ∈ □_m`, `𝔼^x_ω[A_t] < ∞` for every `t`,
`𝖬² − A` is a martingale, and `e.process.gn` holds for every `t ≥ 0` and real `q ≥ 1`; and `A` does not depend
on the representative of `∇u`: for every Borel representative `g'`, for almost every `x ∈ □_m`, `𝖯^x_ω`-almost
surely the two processes agree. -/
theorem pathIncrement_martingale (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let L : Vec d → PathLaw d := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let U : Set (Vec d) := cube 0 m
    let u : Vec d → ℝ := continuousSolution M m ξ ω
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let Mp : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t p ↦ pathIncrement U u t p
    let A : ℝ≥0 → ContinuousPath (Vec d) → ℝ≥0∞ := fun t p ↦ pathDissipation U M.nu g t p
    (∀ t p, |Mp t p| ≤ Real.sqrt d * (3 : ℝ) ^ m) ∧
    (∀ x ∈ U, Martingale Mp ContinuousPath.canonicalFiltration (L x).toMeasure) ∧
    (∀ᵐ x ∂volume.restrict U,
      (∀ t, ∫⁻ p, A t p ∂(L x).toMeasure < ⊤) ∧
      Martingale (fun t p ↦ Mp t p ^ 2 - (A t p).toReal) ContinuousPath.canonicalFiltration
        (L x).toMeasure ∧
      ∀ t : ℝ≥0, ∀ q : ℝ, 1 ≤ q →
        ∫⁻ p, ENNReal.ofReal (Mp t p ^ 2) ∂(L x).toMeasure = ∫⁻ p, A t p ∂(L x).toMeasure ∧
        ∫⁻ p, A t p ^ q ∂(L x).toMeasure ≤
          ENNReal.ofReal ((4 * q) ^ q) * ∫⁻ p, pathMaxIncrement U u t p ^ (2 * q) ∂(L x).toMeasure) ∧
    ∀ g' : Vec d → Vec d, Measurable g' → (∀ᵐ x ∂volume.restrict U, g' x = g x) →
      ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure, ∀ t : ℝ≥0,
        pathDissipation U M.nu g' t p = A t p :=
  by exact LagrangianIntermittency.Provider.pathIncrement_martingale hd hγ M m hω ξ hξ

end

end LagrangianIntermittency
