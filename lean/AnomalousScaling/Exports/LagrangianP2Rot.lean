module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
public import AnomalousScaling.Prelim.Defs.Rotation

/-!
# Rotations, for *Lagrangian intermittency*

Public imports, for `LagrangianIntermittency`, of two results used for the rotation of the diffusion. No
statement is repeated here. Each import, with what it provides:

* `Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen`:
  `IsScalarForcedWeakSolution.congr_datum` (a scalar forced weak solution stays one when the
  datum is changed on a set where the two agree).
* `AnomalousScaling.Prelim.Defs.Rotation`: the pullback `H10Function.rotatePull` of `H¹₀` along an
  orthogonal `R`, the `H¹` pullback `H1Function.rotatePull`, and the equation lemma
  `H10Function.rotatePull_toH1Function` identifying the `H¹` part of the former with the latter.
-/
