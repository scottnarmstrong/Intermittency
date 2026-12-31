# AZCondensed

The formalization of [*Anomalous scaling of structure functions in self-similar random incompressible flows*](../../papers/anomalous-scaling/anomalous-scaling.pdf) (Scott Armstrong, Shayan Zahedi), with the proof which is given in the paper. The [table](../docs/anomalous-scaling.md) leads from each numbered statement to the Lean theorem which proves it.

- `Frozen/`: the main theorems and the propositions, one statement per file. `Frozen/Defs/`: the definitions on which they depend. `Provider/`: the proofs of these statements, which are put together in `Assembly/` from the results in the other folders.
- `Statements/`: five of the lemmas in their final form.
- `Model/`: the shell model, the solutions, their dependence on the realization, and the observations (Sections 2 and 3).
- `Prelim/`: Poisson equations on cubes, fractional norms, affine approximation, averages over rotations, and other general tools (mostly Section 3).
- `Homogenization/`: the homogenization estimates (Proposition 3.3), deduced from the library Superdiffusion.
- `Fresh/`: the linear response to the new shells and its covariance (Section 4).
- `Local/`, `LocalStability/`: the comparison on one cube and the affine approximation on nested cubes (Sections 3.7 and 3.8), the localized regularity (Section 5), and the local comparison with the new shells (Section 7).
- `Maximal/`: the second moment of the averages over space (Section 6).
- `TwoLevel/`: the comparison on two levels and the first scales (Section 7).
- `Slopes/`: the cancellation of the first-order errors (Section 8).
- `Induction/`, `Growth/`, `Main/`: the induction on the scale and the proofs of the main theorems (Section 9).
- `Defs/`, `Misc2/`: a few definitions and lemmas which several of these folders use.
