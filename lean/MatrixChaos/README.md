# MatrixChaos

Proofs of the theorems of *Non-symmetric matrix multiplicative chaos and isotropic stochastic flows*. The library uses only Mathlib.

- `Frozen/`: the statements of the paper, one declaration per file. `Frozen/Defs/`: the definitions. `Provider/`: the proofs of these statements.
- `Tensor/`, `Kernel/`, `Fields/`: isotropic covariances, kernels and Gaussian matrix fields.
- `Brownian/`, `Process/`, `Lengths/`, `Angular/`, `Tree/`: Brownian motion on SL(d), its action on lengths and volumes, its directions, and the Brownian motions indexed by a tree.
- `Composition/`: the composition chaos. `Separable/`, `Energy/`, `Noise/`: the separable chaos, its energy measure, and the convergence to white noise.
- `Comparisons/`, `Commutator/`, `Triadic/`: the comparison of the two chaoses with each other and with the chaos of symmetric matrices. `External/`: an example which satisfies the hypotheses of the theorem of Chevillard, Rhodes and Vargas on symmetric matrices, which the paper cites.
- `Spectra/`: the dimensions of the energy measures. `Ext/`, `Common/`: auxiliary results.

Where a comment in the code has another number for a result, the [table](../docs/matrix-chaos.md) gives the one in the PDF.
