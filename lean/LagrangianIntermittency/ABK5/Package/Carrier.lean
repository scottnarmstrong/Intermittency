module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel

/-!
# The carrier bridge between AnomalousScaling and the ABK26 §5 theorems

The §5 theorems of ABK26 (Superdiffusion) live on `Cutoff.CutoffSample d = {ω // LowerTailGood ω}` with the law
`Cutoff.cutoffSampleLaw M`. AnomalousScaling's `coeffField ν m ω` on `ℤ → ShellField d` is by definition the
cutoff coefficient on that subtype, so a sample of the §5 carrier is an environment for `coeffField`
(`liabk5_coeffField_eq`), and the Dirichlet predicate transports (`liabk5_isDirichletSolutionAt_coeffField`).
`sigmaBar` agrees definitionally (`liabk5_sigmaBar_eq`), and `IsShellModel` projects to the two hypotheses of
the §5 theorems (`liabk5_isShellModel`).
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Homogenization

namespace LagrangianIntermittency

variable {d : ℕ}

/-- On a sample of the §5 carrier, AnomalousScaling's `coeffField` is the cutoff coefficient field. -/
theorem liabk5_coeffField_eq (ν : ℝ) (m : ℤ) (ω : Cutoff.CutoffSample d) :
    AnomalousScaling.coeffField ν m ω.1 = Cutoff.coefficientCutoff ν m ω := by
  simp [AnomalousScaling.coeffField, ω.2]

/-- The Dirichlet predicate (5.4) for `coeffField` on a §5 sample is the one for the cutoff coefficient. -/
theorem liabk5_isDirichletSolutionAt_coeffField (M : ABKModel d) (m : ℤ) (ω : Cutoff.CutoffSample d)
    (y : Vec d) (n : ℤ) (u : H1Function (cubeSetAt y n)) (g : Vec d → Vec d) :
    IsDirichletSolutionAt (AnomalousScaling.coeffField M.nu m ω.1).toCoeffField y n u g ↔
      IsDirichletSolutionAt (Cutoff.coefficientCutoff M.nu m ω).toCoeffField y n u g := by
  rw [liabk5_coeffField_eq]

/-- AnomalousScaling's `sigmaBar` is the annealed `σ̄_l` of §5. -/
theorem liabk5_sigmaBar_eq (M : ABKModel d) (l : ℤ) :
    AnomalousScaling.sigmaBar M l = (Annealed.sigmaBar M l : ℝ) := rfl

/-- `IsShellModel M γ c*` gives the two hypotheses `M.gamma = γ` and `Disorder.cstar M = c*` of the §5 theorems. -/
theorem liabk5_isShellModel {M : ABKModel d} {γ cstar : ℝ} (h : AnomalousScaling.IsShellModel M γ cstar) :
    M.gamma = γ ∧ Disorder.cstar M = cstar :=
  ⟨h.1, h.2.1⟩

end LagrangianIntermittency
