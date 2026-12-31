# From the papers to Lean

Each page lists the numbered statements of one paper, with their numbers in the PDF, and links each of them to its Lean statement. A last section on each page has notes on the form of the Lean statements. Where a comment in the code has another number for a result, the number on these pages is the one in the PDF.

- [Anomalous scaling of structure functions in self-similar random incompressible flows](anomalous-scaling.md): the main paper, with all of its lemmas and propositions.
- [The long version of the same paper](anomalous-scaling-long-version.md): the assumptions, the definitions and the main theorems. Four of the companion papers build on this version.
- [The intermittent field of a self-similar random incompressible flow](intermittent-field.md)
- [Lagrangian intermittency and refined similarity in self-similar random incompressible flows](lagrangian-intermittency.md)
- [Non-symmetric matrix multiplicative chaos and isotropic stochastic flows](matrix-chaos.md)
- [Quenched intermittency](quenched-intermittency.md)
- [The multifractal structure of a scalar in a self-similar random incompressible flow](multifractal-structure.md)

Points of $\mathbb{R}^d$ are functions `Fin d → ℝ`, except in `MatrixChaos`, where they are elements of `EuclideanSpace ℝ (Fin d)` with the Euclidean norm. The norm of `Fin d → ℝ` in Lean is the maximum norm, whose balls are cubes; Euclidean lengths of such functions are written `vecNorm` or `euclidNorm`. In the papers other than *Matrix chaos*, the block length is $h=\lceil\kappa\vert\log_3\gamma\vert\rceil$. In `AZCondensed` the number $\kappa$ is $\frac34$, as in the main paper, and in the other libraries it is any fixed number in $(\frac23,1)$.
