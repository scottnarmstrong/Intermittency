# AnomalousScaling

The formalization of the [long version](../../papers/anomalous-scaling/long-version/anomalous-scaling-long-version.pdf) of *Anomalous scaling of structure functions in self-similar random incompressible flows* (Scott Armstrong, Shayan Zahedi). Four of the companion papers build on it. The formalization of the paper itself is the library [`AZCondensed`](../AZCondensed).

- `Frozen/`: the statements of the paper, one declaration per file. `Frozen/Defs/`: the definitions. `Provider/`: the proofs of these statements.
- `Model/`: the shell model, the solution and the structure function. `Step/`, `Proof/`: the recurrence for the structure functions and the induction which gives the main theorem.
- `Prelim/`, `Fresh/`, `Root/`, `Weighted/`: preliminary estimates, the block of new shells, the expansions of the averages over subcells, and the weighted moments.
- `TwoLevel/`, `Block/`: the comparison of two levels, and its consequences for one block.
- `SecondOrder/`, `LocalStability/`, `FirstOrder/`: the expansion of second order, the local stability of the solution, and the expansion of first order. `Constants/`: the order in which the constants are chosen.
- `Interfaces/`: intermediate theorems, stated as propositions. `Discharge/`: their proofs without further hypotheses.
- `Ext/`: increments of the solution, and extensions of these estimates to all orders from one on, which the later papers use. `Exports/`: results used by the other libraries. `Common/`: general lemmas.

Where a comment in the code has another number for a result, the [table](../docs/anomalous-scaling-long-version.md) gives the numbers in the long version and in the paper.
