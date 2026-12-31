module

public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
public import LagrangianIntermittency.Frozen.Defs.annealedExponent
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep
public import LagrangianIntermittency.Frozen.Defs.truncateShells
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.startAverage
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.rotContinuousSolution
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagFlatness
public import LagrangianIntermittency.Frozen.Defs.exitThreshold
public import LagrangianIntermittency.Frozen.Defs.IsInviscidLaw
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import LagrangianIntermittency.Frozen.Defs.incrementStructureFn
public import LagrangianIntermittency.Frozen.Defs.incrementExponent
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.inviscidAnnealedExponent
public import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
public import LagrangianIntermittency.Frozen.isContinuousRep_unique
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
public import LagrangianIntermittency.Frozen.continuousSolution_eq
public import LagrangianIntermittency.Frozen.rotContinuousSolution_eq
public import LagrangianIntermittency.Frozen.inviscidDiffusion_eq
public import LagrangianIntermittency.Frozen.ae_isInviscidLaw_inviscidDiffusion
public import LagrangianIntermittency.Frozen.inviscidResolvent_eq
public import LagrangianIntermittency.Frozen.windowOf_apply

/-!
# LagrangianIntermittency

Formalization of *Lagrangian intermittency and refined similarity in self-similar random
incompressible flows*. In the libraries of this package this paper is called *Lagrangian
intermittency*.

`LagrangianIntermittency.Frozen` holds the statements of the paper, one declaration per file, and
`LagrangianIntermittency.Frozen.Defs` the definitions which they use.
`LagrangianIntermittency.Provider` holds the proofs of the statements, and the other folders the
material of the proofs.

The library builds on AnomalousScaling (the paper AZ), MatrixChaos (*Matrix multiplicative chaos*),
IntermittentField (*The intermittent field*) and SpontaneousStochasticity. SS is S. Armstrong, A.
Bou-Rabee and T. Kuusi, *Spontaneous stochasticity and anomalous dissipation in self-similar random
incompressible flows*, and SpontaneousStochasticity the library of its formalization.

References to the source have the form `(08:488)`, line 488 of the section file whose name begins
with `08`, or `sections/08-weighted.tex:488`. The numbers of lines, theorems and sections in the
comments sometimes differ from the current ones. The tables in the folder `docs` lead from the
numbers in the paper to the files.
-/
