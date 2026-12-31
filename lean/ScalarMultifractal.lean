module

public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.totalVariation_apply_of_nonneg
public import ScalarMultifractal.Frozen.traceMeasure_apply
public import ScalarMultifractal.Frozen.trace_mul_vecMulVec_self
public import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply

public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.pairIncrementAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent
public import ScalarMultifractal.Frozen.Defs.qrDrift
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
public import ScalarMultifractal.Frozen.energyMeasureOf_apply

public import ScalarMultifractal.Frozen.Defs.addressCell
public import ScalarMultifractal.Frozen.Defs.tiltedLogVariance
public import ScalarMultifractal.Frozen.Defs.IsViscousResolvent
public import ScalarMultifractal.Frozen.Defs.IsForcedScalarSetting
public import ScalarMultifractal.Frozen.existsUnique_forcedScalarSetting
public import ScalarMultifractal.Frozen.forced_damped_scalar

/-!
# ScalarMultifractal

Formalization of *The multifractal structure of a scalar in a self-similar random incompressible
flow*. In the libraries of this package this paper is called *The multifractal structure*.

`ScalarMultifractal.Frozen` holds the statements of the paper, one declaration per file, and
`ScalarMultifractal.Frozen.Defs` the definitions which they use. `ScalarMultifractal.Provider` holds
the proofs of the statements, and the other folders the material of the proofs.

The library builds on AnomalousScaling (the paper AZ), MatrixChaos (*Matrix multiplicative chaos*),
IntermittentField (*The intermittent field*), LagrangianIntermittency (*Lagrangian intermittency*),
QuenchedIntermittency (*Quenched intermittency*) and SpontaneousStochasticity. SS is S. Armstrong,
A. Bou-Rabee and T. Kuusi, *Spontaneous stochasticity and anomalous dissipation in self-similar
random incompressible flows*, and SpontaneousStochasticity the library of its formalization.

References to the source have the form `(08:488)`, line 488 of the section file whose name begins
with `08`, or `sections/08-weighted.tex:488`. The numbers of lines, theorems and sections in the
comments sometimes differ from the current ones. The tables in the folder `docs` lead from the
numbers in the paper to the files.
-/
