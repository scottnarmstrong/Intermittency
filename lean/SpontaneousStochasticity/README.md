# SpontaneousStochasticity

The part of the formalization of *Spontaneous stochasticity and anomalous dissipation in self-similar random incompressible flows* (Scott Armstrong, Ahmed Bou-Rabee, Tuomo Kuusi) on which the companion papers build. The full formalization is at https://github.com/scottnarmstrong/SpontaneousStochasticity.

- `Frozen/`: the statements, one declaration per file, among them Theorems 1.1, 1.5 and 1.7 of the paper. `Frozen/Defs/`: the definitions. `Provider/`: the proofs of these statements.
- `Interfaces/`: the intermediate results, stated as propositions. `Credit/`: their proofs without further hypotheses.
- The other folders follow the steps of the proof. `Blocksetup/`, `LocalBlock/`, `Omit/`, `Reinsert/`, `Contract/`: the contraction in one block of shells. `Energy/`, `Bilinear/`: the rate of convergence. `Closed/`: exits from cubes.
- `LimitSelection/`, `PathModulus/`, `Markov/`: the limit of the path laws. `Current/`, `Domain/`, `Endpoint/`: currents and the domain of the generator. `Invariance/`, `Scalar/`, `Energyform/`: the scalar and its dissipation.
