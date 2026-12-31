module

public import Algsuperdiff.Process.Trajectory.ExitTimeChaining
public import Algsuperdiff.Section5.Support.LengthTimeScale

/-!
# Exit-time scales for *Lagrangian intermittency*

Public imports, for `LagrangianIntermittency`, of the exit-time quantities used for the good cubes and the
crossings. No statement is repeated here. Each import, with what it provides:

* `Algsuperdiff.Process.Trajectory.ExitTimeChaining`:
  `Algsuperdiff.Process.ContinuousPath.discountedStoppingWeight`, the discounted finite-time
  weight of an extended-real time, which appears in the lemmas on Laplace transforms in the folder
  `Goodexit` of SpontaneousStochasticity.
* `Algsuperdiff.Section5.Support.LengthTimeScale`:
  `Algsuperdiff.Section5.Support.lengthTimeScale`, the time scale attached to a length scale,
  and `Algsuperdiff.Section5.Support.exitTimeScale_le_three_halves_mul_lengthTimeScale`,
  comparing the running exit-time scale with it.
-/
