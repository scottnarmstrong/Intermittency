module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.GarsiaNeveu.MomentBound
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Process.Quadratic.Dissipation
import LagrangianIntermittency.Process.Quadratic.SquareMartingale

/-! Proof of the theorem `LagrangianIntermittency.pathIncrement_martingale` (Proposition 4.4(d),
`sections/01-statements.tex:512-515`, `sections/07-diffusion.tex:35-61`): clauses (i), (ii) from
`Process.Martingale`, clauses (iii) and (iv) from `Process.Quadratic`, and the Garsia–Neveu bound
from `Process.GarsiaNeveu`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 4.4(d) (`01-statements.tex:512–515`); see
`LagrangianIntermittency.pathIncrement_martingale`. -/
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
  by
  have : NeZero d := ⟨by omega⟩
  intro L U u g Mp A
  have hUo : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  have huc : Continuous u := (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  have hgm : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
  have hbd : ∀ t p, |Mp t p| ≤ Real.sqrt d * (3 : ℝ) ^ m := fun t p ↦
    Process.ljmartA_abs_pathIncrement_le M m hξ ω t p
  have hmart : ∀ x ∈ U, Martingale Mp ContinuousPath.canonicalFiltration (L x).toMeasure :=
    fun x hx ↦ Process.ljmartA_martingale hd hγ M m hω ξ hx
  refine ⟨hbd, hmart, ?_, Process.ljmartB_dissipation_congr hd hγ M m hω ξ⟩
  filter_upwards [Process.ljmartB_square_martingale hd hγ M m hω ξ,
    ae_restrict_mem hUo.measurableSet] with x hB hx
  obtain ⟨hfin, hZ, heq⟩ := hB
  exact ⟨hfin, hZ, fun t q hq ↦ ⟨heq t, Process.ljgn_lintegral_dissipation_rpow_le hUo M.nu hgm
    huc hbd (hmart x hx) hZ hfin t hq⟩⟩

end

end LagrangianIntermittency.Provider
