# LagrangianIntermittency

Proofs of the theorems of *Lagrangian intermittency and refined similarity in self-similar random incompressible flows*.

- `Frozen/`: the statements of the paper, one declaration per file. `Frozen/Defs/`: the definitions. `Provider/`: the proofs of these statements.
- `Cubes/`, `Similarity/`, `Peclet/`, `Floor/`: energy and increments of the scalar in cells, refined similarity, large Péclet number, and the lower bound for the dissipation.
- `Process/`, `Diffusion/`, `Exit/`, `Continuity/`, `Sobolev/`, `Paths/`: the diffusion, its exit times, and the change of the scalar along a path.
- `PathMoments/`, `PathWings/`: moments along the path. `Decay/`: the decay of the scalar.
- `Invariance/`, `Affine/`, `PathLaw/`, `Laws/`, `Tree/`: the invariance principle, the limit law along the path, and the joint law at several scales.
- `InviscidRes/`: the resolvent at zero viscosity. `ABK5/`: estimates for the process from the paper *Superdiffusion and anomalous regularization in self-similar random incompressible flows*.
- `Brownian/`, `Stochastic/`, `Ext/`, `Common/`: auxiliary results.

Where a comment in the code has another number for a result, the [table](../docs/lagrangian-intermittency.md) gives the one in the PDF.
