# Anomalous scaling of structure functions: the long version

This page relates the main theorems of the [long version](../../papers/anomalous-scaling/long-version/anomalous-scaling-long-version.pdf) of *Anomalous scaling of structure functions in self-similar random incompressible flows* to the Lean library [`AnomalousScaling`](../AnomalousScaling), which is the formalization of its proof. Four of the companion papers build on this version, and their libraries import the definitions below. The numbers are those of the long version, and the last column gives those of the paper. The formalization of the paper itself, with its shorter proof, is the library `AZCondensed`; see [its page](anomalous-scaling.md).

| Statement | Lean | Remarks |
|---|---|---|
| Assumption 1.1 (Shell model) | [`ABKModel`](https://github.com/scottnarmstrong/Superdiffusion/blob/880be9a90376a8fcf233b71d2716d55be46e9b5f/Algsuperdiff/Section3/Model.lean), [`IsShellModel`](../AnomalousScaling/Frozen/Defs/IsShellModel.lean), [`PointRangeDependence`](../AnomalousScaling/Frozen/Defs/PointRangeDependence.lean) | `ABKModel` is the structure of the library Superdiffusion: the law of the shells, $\nu\gt0$ and $0\lt\gamma\le\frac14$. `IsShellModel` fixes the values of $\gamma$ and $c_\star$ and adds the range of dependence. Assumption 2.1 of the paper. |
| Assumption 1.2 (Rotational invariance) | [`IsRotationInvariant`](../AnomalousScaling/Frozen/Defs/IsRotationInvariant.lean) | Assumption 2.2 of the paper. |
| The fields $\mathbf{k}_m$ and $\mathbf{a}_m$, Section 1.2 | [`cutoffSum`](../AnomalousScaling/Frozen/Defs/cutoffSum.lean), [`coeffField`](../AnomalousScaling/Frozen/Defs/coeffField.lean) | The fields are defined for every realization, with $\mathbf{k}_m=0$ on a null set where the series does not converge. |
| The effective diffusivity $\overline{\mathbf{s}}_m$, Section 1.2 | [`sigmaBar`](../AnomalousScaling/Frozen/Defs/sigmaBar.lean) | |
| The solutions with affine boundary values, Section 1.2 | [`IsWeakSolution`](../AnomalousScaling/Frozen/Defs/IsWeakSolution.lean), [`existsUnique_isWeakSolution`](../AnomalousScaling/Frozen/existsUnique_isWeakSolution.lean), [`solutionZeroTrace`](../AnomalousScaling/Frozen/Defs/solutionZeroTrace.lean), [`solutionGrad`](../AnomalousScaling/Frozen/Defs/solutionGrad.lean), [`solutionFun`](../AnomalousScaling/Frozen/Defs/solutionFun.lean), [`eq_solution_iff`](../AnomalousScaling/Frozen/eq_solution_iff.lean) | Existence and uniqueness, and the solution itself. Lemma 2.3 of the paper. |
| The structure function $\mathcal{S}_p(m)$, equation (1.3) | [`cube`](../AnomalousScaling/Frozen/Defs/cube.lean), [`rotCube`](../AnomalousScaling/Frozen/Defs/rotCube.lean), [`cellMoment`](../AnomalousScaling/Frozen/Defs/cellMoment.lean), [`haarO`](../AnomalousScaling/Frozen/Defs/haarO.lean), [`kappa`](../AnomalousScaling/Frozen/Defs/kappa.lean), [`normalization`](../AnomalousScaling/Frozen/Defs/normalization.lean), [`structureFunction`](../AnomalousScaling/Frozen/Defs/structureFunction.lean) | Definition 3.1 of the paper. |
| The structure function $\mathcal{D}_p(m,r)$, equation (1.6) | [`incrementStructure`](../AnomalousScaling/Frozen/Defs/incrementStructure.lean), [`incrementStructure_eq_of_ae`](../AnomalousScaling/Frozen/incrementStructure_eq_of_ae.lean) | The last theorem says that the value does not depend on the representative of the solution. |
| The exponent $A_d(p)$, Section 1.2 | [`growthExponent`](../AnomalousScaling/Frozen/Defs/growthExponent.lean) | |
| The parameters $h$ and $\varrho_m$, Section 1.2 | [`blockLength`](../AnomalousScaling/Frozen/Defs/blockLength.lean), [`molecularRatio`](../AnomalousScaling/Frozen/Defs/molecularRatio.lean) | |
| The structure functions of one realization, Section 1.3 | [`rotStructure`](../AnomalousScaling/Frozen/Defs/rotStructure.lean), [`sampleStructure`](../AnomalousScaling/Frozen/Defs/sampleStructure.lean) | |
| Theorem 1.3 (Uniform growth of the structure function) | [`fixed_p_growth`](../AnomalousScaling/Frozen/fixed_p_growth.lean) | Theorem 1.1 of the paper. |
| Theorem 1.5 (Increments) | [`increments`](../AnomalousScaling/Frozen/increments.lean) | Theorem 1.2 of the paper. |
| Corollary 1.4 (Almost-sure upper bound) | [`as_upper`](../AnomalousScaling/Frozen/as_upper.lean) | Corollary 1.3 of the paper. |

## Notes on the Lean statements

- **Block length.** As in the long version, $h=\lceil\kappa\vert\log_3\gamma\vert\rceil$ with any fixed $\kappa\in(\frac23,1)$, on which the constants depend. The paper takes $\kappa=\frac34$.
- **Comparison of two outer scales for the increments.** The conditions are written as in the long version, $r\le3^{m_0-5}$ and $\log(3^{m_0}/r)\le6\log3$.
- **Increments.** The Lean theorem also asserts that the increment moment is a measurable function of the realization.
- **The almost sure upper bound.** The Lean theorem states Theorem 1.3 again, so that both use the same constants, and it bounds the two upper limits separately. This is the same as the bound for their maximum.
