module

public import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
public import Algsuperdiff.Section5.Support.ShellPerturbation

/-!
# ABK26 norm-bridge inputs for the *intermittent field* cell pairing

Re-exports, for `IntermittentField`, the lemmas of ABK26 used in
`IntermittentField/Inviscid/Cell/Div.lean` (*The intermittent field*,
`sections/07-inviscid.tex:86`):

* `Algsuperdiff.Section3.Provider.BadEvents.frozen_matrixDerivativeNorm_eq` and
  `Algsuperdiff.Section3.Provider.BadEvents.frozen_matrixSecondDerivativeNorm_eq` (the Section 2.4
  matrix-derivative norms are the `ShellField` ones);
* `Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm`,
  `Algsuperdiff.Section5.Support.norm_le_sqrt_dim_mul_matrixDerivativeNorm`,
  `Algsuperdiff.Section5.Support.norm_le_dim_mul_matrixDerivativeNorm`,
  `Algsuperdiff.Section5.Support.norm_le_dim_mul_matrixSecondDerivativeNorm` (the Hessian
  conversion `‖H‖ ≤ d · ‖H‖_{op,op}`), `Algsuperdiff.Section5.Support.sqrt_dim_le_dim`;
* `Algsuperdiff.Section5.Support.vecNorm_smul` and
  `Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm` (the `vecNorm` helpers).

No statement is restated here: the module consists of the public imports only.
-/
