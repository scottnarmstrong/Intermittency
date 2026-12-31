# The proofs in Lean

[Front page](../README.md) · [From the papers to Lean](docs/README.md)

This folder contains the formalization of the six papers in Lean 4, with everything that they use and that is not already in one of the libraries on which they depend. It is one Lake package.

The library `AZCondensed` is the formalization of the main paper and of its proof, as it is written in the 77 pages of the PDF. Every numbered result of the paper is proved in it. The name stands for *Armstrong and Zahedi, condensed*, because this proof is much shorter than the one in an earlier [long version](../papers/anomalous-scaling/README.md#where-to-find-what), which is formalized in `AnomalousScaling`. Neither of these two libraries uses the other. `AZCondensed` has its own copy of the basic definitions, and in its proof files a comment says where a file is adapted from `AnomalousScaling`. The libraries of four of the companion papers build on `AnomalousScaling`, and `MatrixChaos` uses only Mathlib.

| Library | Paper | Lines |
|---|---|---|
| [`AZCondensed`](AZCondensed) | [*Anomalous scaling of structure functions*](../papers/anomalous-scaling/README.md) | 123,000 |
| [`AnomalousScaling`](AnomalousScaling) | The [long version](../papers/anomalous-scaling/README.md#where-to-find-what) of the same paper | 258,000 |
| [`IntermittentField`](IntermittentField) | [*The intermittent field*](../papers/intermittent-field/README.md) | 162,000 |
| [`LagrangianIntermittency`](LagrangianIntermittency) | [*Lagrangian intermittency and refined similarity*](../papers/lagrangian-intermittency/README.md) | 89,000 |
| [`MatrixChaos`](MatrixChaos) | [*Non-symmetric matrix multiplicative chaos*](../papers/matrix-chaos/README.md) | 177,000 |
| [`QuenchedIntermittency`](QuenchedIntermittency) | [*Quenched intermittency*](../papers/quenched-intermittency/README.md) | 152,000 |
| [`ScalarMultifractal`](ScalarMultifractal) | [*The multifractal structure*](../papers/multifractal-structure/README.md) | 130,000 |

`AZCondensed`, `AnomalousScaling` and `MatrixChaos` do not depend on the other libraries of this package. `IntermittentField` uses the last two of them, `LagrangianIntermittency` uses these three, `QuenchedIntermittency` uses these four, and `ScalarMultifractal` uses all five.

## What is proved, and where to read it

One does not need to read the proofs to know what they prove. It is enough to read the statements and the definitions on which they rest.

**The statements.** In each library, the folder `Frozen` contains the statements of the main theorems, one for each file, and `Frozen/Defs` contains the definitions. The name says that these statements are fixed, and do not change with the proofs. The [tables](docs/README.md) lead from each numbered result of the papers to the corresponding file, and they explain the differences in form.

**The challenges.** Fourteen groups of theorems are stated a second time, in files which use nothing but [Mathlib](https://github.com/leanprover-community/mathlib4). Such a file, called `Challenge.lean`, contains every definition which is needed, and the proofs of its theorems are left open on purpose. The file `Solution.lean` next to it proves the same theorems from the libraries. The *comparator*, a program which belongs to Lean, checks that the two statements are the same. The folder `MatrixChaosChallenges` holds the five challenges of *Matrix chaos*, and `QuenchedIntermittencyChallenges` holds the other nine. There is no challenge for *The multifractal structure*.

| Challenge | Content |
|---|---|
| [`AZC`](QuenchedIntermittencyChallenges/AZC) | [*Anomalous scaling*](docs/anomalous-scaling.md): Theorems 1.1 and 1.2 and Corollary 1.3: the exponents of the averages over cells and of the increments, and the almost sure upper bound. They are proved from the library `AZCondensed`. The files which translate the definitions are shared with `AS`, and they use `AnomalousScaling`; the example of a flow comes from `IntermittentField` |
| [`AS`](QuenchedIntermittencyChallenges/AS) | The [long version](docs/anomalous-scaling-long-version.md) of the same paper: Theorem 1.3 and Corollary 1.4, which are Theorem 1.1 and Corollary 1.3 of the paper with a general parameter in the block length. They are proved from the library `AnomalousScaling` |
| [`IF-C`](QuenchedIntermittencyChallenges/IF-C) | [*The intermittent field*](docs/intermittent-field.md): Theorem 3.2, Corollary 3.3 and Corollary 3.4(b,c): the matrices of many cells converge to a tree of Brownian motions |
| [`IF-D`](QuenchedIntermittencyChallenges/IF-D) | [*The intermittent field*](docs/intermittent-field.md): Corollaries 3.4(a) and 3.5 to 3.8: moments, energies, isotropy, joint structure functions and spatial averages |
| [`IF-F`](QuenchedIntermittencyChallenges/IF-F) | [*The intermittent field*](docs/intermittent-field.md): Theorem 3.11: the corrections of second order; and Proposition 3.7 of *Quenched intermittency*: the field is not a separable chaos |
| [`LAG-AE`](QuenchedIntermittencyChallenges/LAG-AE) | [*Lagrangian intermittency*](docs/lagrangian-intermittency.md): Theorems 3.1, 3.5, 3.9, 3.11, 3.13 and 3.15, with their corollaries and Propositions 3.10, 3.14 and 3.16 |
| [`LAG-L`](QuenchedIntermittencyChallenges/LAG-L) | [*Lagrangian intermittency*](docs/lagrangian-intermittency.md): Theorems 3.18 and 3.21 and Corollaries 3.19 and 3.20: the change of the scalar along the path and refined similarity |
| [`MC-COMP`](MatrixChaosChallenges/MC-COMP) | [*Matrix chaos*](docs/matrix-chaos.md): Theorem 3.6: the limit of the composition chaos for small intensity and many scales |
| [`MC-SEP-A`](MatrixChaosChallenges/MC-SEP-A) | [*Matrix chaos*](docs/matrix-chaos.md): Theorems 4.4 and 4.5: the separable chaos when second moments are bounded, and its energy measure |
| [`MC-SEP-B`](MatrixChaosChallenges/MC-SEP-B) | [*Matrix chaos*](docs/matrix-chaos.md): Theorems 4.6 and 4.7: convergence to white noise when second moments diverge, and the limit for small intensity |
| [`MC-DIV`](MatrixChaosChallenges/MC-DIV) | [*Matrix chaos*](docs/matrix-chaos.md): Theorem 5.1: the two chaoses differ on divergence-free fields |
| [`MC-SYM`](MatrixChaosChallenges/MC-SYM) | [*Matrix chaos*](docs/matrix-chaos.md): Theorem 5.4: neither chaos is the chaos of symmetric matrices. Two comparisons in part (iv) have the theorem of Chevillard, Rhodes and Vargas as a hypothesis here, and the library proves them without it |
| [`IF-AB`](QuenchedIntermittencyChallenges/IF-AB) | [*Quenched intermittency*](docs/quenched-intermittency.md): Theorems 3.1 and 3.4: the solution at zero viscosity and its exponents |
| [`QI`](QuenchedIntermittencyChallenges/QI) | [*Quenched intermittency*](docs/quenched-intermittency.md): Theorems 4.1, 4.3, 4.7 and 4.10, Corollaries 4.2 and 4.8, Propositions 4.4 and 4.6: almost sure bounds and the logarithmic rates |

## The foundations

The package builds on six public libraries. The first five are fixed at exact commits in [`lakefile.lean`](lakefile.lean) and [`lake-manifest.json`](lake-manifest.json), and the part of the sixth which is needed is contained in this folder.

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining): coarse-grained diffusion matrices and their analysis.
- [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess): the construction of diffusion processes.
- [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean): the regularity theory of elliptic equations in divergence form. Only `AZCondensed` uses it.
- [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion): the model, and the homogenization estimates of [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142), on which the main paper is based.
- [SpontaneousStochasticity](https://github.com/scottnarmstrong/SpontaneousStochasticity): the regularity and the zero-viscosity limit of the diffusion, from the second paper of the same authors. Four of the companion papers use it. The folder [`SpontaneousStochasticity`](SpontaneousStochasticity) contains the part which they need, 277,000 lines, in the form in which they use it.

## How to check it

One needs [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and Python. The comparator needs Linux and [bubblewrap](https://github.com/containers/bubblewrap), with the right to create user namespaces.

```bash
git clone https://github.com/scottnarmstrong/Intermittency
cd Intermittency/lean
lake exe cache get        # Mathlib, already compiled
lake build                # the seven libraries
lake build MatrixChaosChallenges QuenchedIntermittencyChallenges
cd ..
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh
```

The build takes many hours. To check the main paper only, it is enough to build its library, with `lake build AZCondensed`.

The first script searches the sources for unproved statements, new axioms and options which weaken Lean. Only the open proofs of the challenge files are allowed. The second asks Lean for the axioms behind the main theorems. Only the three standard ones may occur: `propext`, `Classical.choice` and `Quot.sound`. The third runs the comparator, and it checks the proofs once more with Lean's kernel and with two independent kernels, NanoDa and con-ron. GitHub does the same, with the workflows [`build.yml`](../.github/workflows/build.yml) and [`comparator.yml`](../.github/workflows/comparator.yml).

What no program can check is whether the formal statements say what the papers say. For this one has to read them.

The code in this folder is licensed under the [Apache License 2.0](LICENSE).
