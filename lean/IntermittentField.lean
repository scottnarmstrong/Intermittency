module

public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.CubePair
public import IntermittentField.Frozen.Defs.rotCubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
public import IntermittentField.Frozen.Defs.designAverage
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.height_eq_log_profile_div
public import IntermittentField.Frozen.eq_cubeMatrix_iff
public import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
public import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
public import IntermittentField.Frozen.gradMatrix_ae_eq_iff
public import IntermittentField.Frozen.cubeMatrix_zero_eq_volumeAverageMat
public import IntermittentField.Frozen.structureFn_eq_structureFunction
public import IntermittentField.Frozen.eq_rotCubeMatrix_iff
public import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
public import IntermittentField.Frozen.pathError_eq_cubeError
public import IntermittentField.Frozen.soCentre_iff
public import IntermittentField.Frozen.Defs.generator
public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
public import IntermittentField.Frozen.Defs.SamplingTree
public import IntermittentField.Frozen.Defs.SamplingTree_kernel
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.SamplingTree_prescribedCount
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.generator_eq_integral_isSlBrownian
public import IntermittentField.Frozen.isProbabilityMeasure_designPairLaw
public import IntermittentField.Frozen.designAverage_eq_integral_designLaw
public import IntermittentField.Frozen.cellOf_eq_of_mem
public import IntermittentField.Frozen.Defs.IsInviscidLimit
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
public import IntermittentField.Frozen.isInviscidLimit_unique
public import IntermittentField.Frozen.inviscidSolution_eq
public import IntermittentField.Frozen.height_zero
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.IsSobolevPairing
public import IntermittentField.Frozen.Defs.sobolevPairing
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.l2OnUnitCube
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.flipShells
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.IsSobolevPairing_unique
public import IntermittentField.Frozen.sobolevPairing_eq
public import IntermittentField.Frozen.Defs.shellResponse
public import IntermittentField.Frozen.Defs.IsShellResponseC1
public import IntermittentField.Frozen.Defs.shellResponseC1
public import IntermittentField.Frozen.Defs.shellPotential
public import IntermittentField.Frozen.Defs.compositionPotential
public import IntermittentField.Frozen.Defs.c1NormOn
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Frozen.IsShellResponseC1_unique
public import IntermittentField.Frozen.shellResponseC1_eq
public import IntermittentField.Frozen.isShellResponseC1_shellResponseC1
public import IntermittentField.Frozen.Defs.cubeFaceAvg
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import IntermittentField.Frozen.Defs.radialDisplacement
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.incrementMoment

/-!
# IntermittentField

Formalization of S. Armstrong and S. Zahedi, *The intermittent field of a self-similar random
incompressible flow*. In the libraries of this package this paper is called *The intermittent
field*.

`IntermittentField.Frozen` holds the statements of the paper, one declaration per file, and
`IntermittentField.Frozen.Defs` the definitions which they use. `IntermittentField.Provider` holds
the proofs of the statements, and the other folders the material of the proofs.

The library builds on AnomalousScaling (the paper AZ), on MatrixChaos (*Matrix multiplicative
chaos*) and on SpontaneousStochasticity. SS is S. Armstrong, A. Bou-Rabee and T. Kuusi, *Spontaneous
stochasticity and anomalous dissipation in self-similar random incompressible flows*, and
SpontaneousStochasticity the library of its formalization.

References to the source have the form `(08:488)`, line 488 of the section file whose name begins
with `08`, or `sections/08-weighted.tex:488`. The numbers of lines, theorems and sections in the
comments sometimes differ from the current ones. The tables in the folder `docs` lead from the
numbers in the paper to the files.
-/
