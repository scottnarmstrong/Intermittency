# QuenchedIntermittency

Proofs of the theorems of *Quenched intermittency*, except for the statements about the solution at zero viscosity, which are in the library [`IntermittentField`](../IntermittentField).

- `Frozen/`: the statements of the paper, one declaration per file. `Frozen/Defs/`: the definitions. `Provider/`: the proofs of these statements.
- `Moments/`, `Window/`, `Lower/`: moments of spatial averages, the estimates in a window of scales, and the lower bounds which hold almost surely.
- `Zero/`: zero viscosity. `Flat/`, `Gauss/`, `Gaussian/`, `NinthLimit/`: the sets on which the gradient or the energy vanishes, and laws with a Gaussian component. `Separation/`: the separation of the averaged and the almost sure exponents.
- `Ext/`: large orders, the order of the exponents in γ, and other classes of shells.
- `Bridge/`, `Order/`, `Common/`: auxiliary results.

Where a comment in the code has another number for a result, the [table](../docs/quenched-intermittency.md) gives the one in the PDF.
