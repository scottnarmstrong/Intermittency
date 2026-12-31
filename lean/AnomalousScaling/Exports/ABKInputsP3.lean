module

public import Algsuperdiff.Frozen.Section4.S5ErrorMomentBound
public import Algsuperdiff.Section5.Provider.LocalizedErrorScaling
public import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
public import Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional
public import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# ABK26 and Homogenization inputs for *The intermittent field*

Re-exports, for `IntermittentField`, five results used by *The intermittent field* Lemmas 7.1 and 7.2 (07:54
onwards):

* `Algsuperdiff.Frozen.Section4.s5_error_moment_bound` (ABK26 (5.8)) and
  `Algsuperdiff.Section5.Provider.eLpNorm_top_sub_le_localizedError`;
* `Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict` (restriction of weak solutions
  of the divergence-form equation to a subdomain),
  `Algsuperdiff.Frozen.Section24.lambda_sensitivity_unconditional` (ABK26 Lemma 2.20) and
  `Homogenization.H10Function.extendByZeroToOpenSuperset` (zero extension of an `H¹₀` function to an open
  superset).

No statement is restated here: the module consists of the public imports only.
-/
