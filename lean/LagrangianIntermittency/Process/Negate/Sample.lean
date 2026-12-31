module

public import AnomalousScaling.Frozen.Defs.coeffField
public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import AnomalousScaling.Exports.LagrangianP2
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec

/-! # The reflected sample `−ω`

`sections/07-diffusion.tex:3` and `:10`. The regularity event `Ω_♮` is invariant under `ω ↦ −ω`, the
removal of the shells above `m` commutes with it, the cutoff coefficient field of `−ω` is the
transpose of that of `ω`, and the cutoff diffusion of `±ω` is SS's canonical viscous family of
`±ω^{(m)}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- `Ω_♮` is invariant under negation of all shells (07:10, `S(−ω) = S(ω)`). -/
theorem ljnegs_mem_omegaReg {γ : ℝ} {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ShellField.negateSequence ω ∈ OmegaReg d γ :=
  (Resolvent.killedNegateSample ⟨ω, hω⟩).2

/-- `(−ω)^{(m)} = −ω^{(m)}`. -/
theorem ljnegs_truncateShells (m : ℤ) (ω : ℤ → ShellField d) :
    truncateShells m (ShellField.negateSequence ω) =
      ShellField.negateSequence (truncateShells m ω) := by
  funext k
  by_cases hk : k ≤ m
  · simp [truncateShells, hk]
  · have h0 (x : Vec d) : (zeroShell : ShellField d) x = 0 := rfl
    simp only [truncateShells, ShellField.negateSequence_apply, ite_eq_right hk]
    exact ShellField.ext fun x ↦ by simp [h0]

/-- The cutoff field of `−ω` is the transpose of the cutoff field of `ω`, for every sample (off
ABK's lower-tail event both are `νI`). -/
theorem ljnegs_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    (coeffField ν m (ShellField.negateSequence ω)).toFun x =
      ((coeffField ν m ω).toFun x).transpose := by
  by_cases h : Cutoff.LowerTailGood ω
  · have h' := Cutoff.lowerTailGood_negate h
    simp only [coeffField, dite_eq_left h, dite_eq_left h']
    exact congrArg (fun a : RegCoeffField d ↦ a.toFun x)
      (Cutoff.coefficientCutoff_negateCutoffSample_eq_adjoint ν m ⟨ω, h⟩)
  · have h' : ¬ Cutoff.LowerTailGood (ShellField.negateSequence ω) := fun hn ↦ by
      have hinv : ShellField.negateSequence (ShellField.negateSequence ω) = ω :=
        funext fun k ↦ ShellField.ext fun y ↦ by simp
      exact h (hinv ▸ Cutoff.lowerTailGood_negate hn)
    simp only [coeffField, dite_eq_right h, dite_eq_right h']
    exact ((Matrix.transpose_smul ν (1 : Mat d)).trans
      (congrArg (ν • ·) Matrix.transpose_one)).symm

/-- On `Ω_♮` the cutoff diffusion of `ω` is SS's canonical viscous family of `ω^{(m)}`. -/
theorem ljnegs_cutoffDiffusion_eq_livePathLawFor (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d}
    (hω : ω ∈ OmegaReg d γ) :
    cutoffDiffusion hd hγ ν m ω =
      Viscous.livePathLawFor hd hγ
        ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ ν :=
  (((cutoffDiffusion_spec hd hγ ν m ω).1 hω).2 _
    (Viscous.livePathLawFor_isViscousPathFamily ..)).symm

/-- On `Ω_♮` the cutoff diffusion of `−ω` is SS's canonical viscous family of the reflected sample
`−ω^{(m)}`, the family of SS's duality between `ω` and `−ω`. -/
theorem ljnegs_cutoffDiffusion (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    cutoffDiffusion hd hγ ν m (ShellField.negateSequence ω) =
      Viscous.livePathLawFor hd hγ
        (Resolvent.killedNegateSample
          ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩) ν := by
  rw [ljnegs_cutoffDiffusion_eq_livePathLawFor hd hγ ν m (ljnegs_mem_omegaReg hω)]
  congr 1
  exact Subtype.ext (ljnegs_truncateShells m ω)

end LagrangianIntermittency.Process
