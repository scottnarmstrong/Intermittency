# The multifractal structure of a scalar in a self-similar random incompressible flow

This page relates [the paper](../../papers/multifractal-structure/multifractal-structure.pdf) to the Lean library [`ScalarMultifractal`](../ScalarMultifractal). The definitions of the field at zero viscosity, of the energy measures and of the exponents $\xi_p$ and $\mu_q$ are in the library [`QuenchedIntermittency`](../QuenchedIntermittency), and the dimensions of measures and sets are in [`MatrixChaos`](../MatrixChaos). Section 2 of the paper fixes the setting and has no numbered statements; the first rows list its objects.

## Definitions, assumptions and main results

| Statement | Lean | Remarks |
|---|---|---|
| Section 2, the field | [`ABKModel`](https://github.com/scottnarmstrong/Superdiffusion/blob/880be9a90376a8fcf233b71d2716d55be46e9b5f/Algsuperdiff/Section3/Model.lean), [`IsShellModel`](../AnomalousScaling/Frozen/Defs/IsShellModel.lean), [`IsRotationInvariant`](../AnomalousScaling/Frozen/Defs/IsRotationInvariant.lean), [`coeffField`](../AnomalousScaling/Frozen/Defs/coeffField.lean), [`sigmaBar`](../AnomalousScaling/Frozen/Defs/sigmaBar.lean), [`molecularRatio`](../AnomalousScaling/Frozen/Defs/molecularRatio.lean), [`blockLength`](../AnomalousScaling/Frozen/Defs/blockLength.lean), [`growthExponent`](../AnomalousScaling/Frozen/Defs/growthExponent.lean), [`structureFn`](../IntermittentField/Frozen/Defs/structureFn.lean), [`inviscidStructureFn`](../IntermittentField/Frozen/Defs/inviscidStructureFn.lean), [`inviscidCellMatrix`](../IntermittentField/Frozen/Defs/inviscidCellMatrix.lean), [`inviscidSolution`](../IntermittentField/Frozen/Defs/inviscidSolution.lean) | In `AnomalousScaling`, `IntermittentField` and `QuenchedIntermittency`. |
| Section 2, the energy measures | [`IsEnergyMeasure`](../IntermittentField/Frozen/Defs/IsEnergyMeasure.lean), [`traceMeasure`](../ScalarMultifractal/Frozen/Defs/traceMeasure.lean), [`slopeEnergyMeasure`](../QuenchedIntermittency/Frozen/Defs/slopeEnergyMeasure.lean), [`centralTraceMeasure`](../ScalarMultifractal/Frozen/Defs/centralTraceMeasure.lean), [`energyMeasureOf`](../ScalarMultifractal/Frozen/Defs/energyMeasureOf.lean), [`energyCellMass`](../ScalarMultifractal/Frozen/Defs/energyCellMass.lean), [`traceMeasure_apply`](../ScalarMultifractal/Frozen/traceMeasure_apply.lean), [`slopeEnergyMeasure_apply`](../ScalarMultifractal/Frozen/slopeEnergyMeasure_apply.lean), [`energyMeasureOf_apply`](../ScalarMultifractal/Frozen/energyMeasureOf_apply.lean) | `energyMeasureOf` is the trace measure $\tau$ or the measure $\mu_\xi$ of a slope. |
| Section 2, averages over cells | [`cubeCells`](../ScalarMultifractal/Frozen/Defs/cubeCells.lean), [`cellDensityAvg`](../ScalarMultifractal/Frozen/Defs/cellDensityAvg.lean), [`cellGradientAvg`](../ScalarMultifractal/Frozen/Defs/cellGradientAvg.lean), [`cellIncrementAvg`](../ScalarMultifractal/Frozen/Defs/cellIncrementAvg.lean), [`pairIncrementAvg`](../ScalarMultifractal/Frozen/Defs/pairIncrementAvg.lean), [`maxCellExponent`](../ScalarMultifractal/Frozen/Defs/maxCellExponent.lean), [`partitionExponent`](../MatrixChaos/Frozen/Defs/partitionExponent.lean) | |
| Section 2, dimensions | [`hausdorffDim`](../MatrixChaos/Frozen/Defs/hausdorffDim.lean), [`packingDim`](../MatrixChaos/Frozen/Defs/packingDim.lean), [`lowerLocalDim`](../MatrixChaos/Frozen/Defs/lowerLocalDim.lean), [`upperLocalDim`](../MatrixChaos/Frozen/Defs/upperLocalDim.lean), [`lowerDimH`](../MatrixChaos/Frozen/Defs/lowerDimH.lean), [`upperDimH`](../MatrixChaos/Frozen/Defs/upperDimH.lean), [`lowerDimP`](../MatrixChaos/Frozen/Defs/lowerDimP.lean), [`upperDimP`](../MatrixChaos/Frozen/Defs/upperDimP.lean), [`exactLevelSet`](../MatrixChaos/Frozen/Defs/exactLevelSet.lean), [`IsExactDimensional`](../MatrixChaos/Frozen/Defs/IsExactDimensional.lean) | In `MatrixChaos`. |
| Section 2, exponents and properties of the law | [`IsInviscidExponent`](../QuenchedIntermittency/Frozen/Defs/IsInviscidExponent.lean), [`IsDissipationExponent`](../QuenchedIntermittency/Frozen/Defs/IsDissipationExponent.lean), [`HasPropertyAN`](../QuenchedIntermittency/Frozen/Defs/HasPropertyAN.lean), [`HasGaussianComponent`](../QuenchedIntermittency/Frozen/Defs/HasGaussianComponent.lean) | In `QuenchedIntermittency`. |
| Section 2, pointwise exponents | [`lowerOscillationOrder`](../QuenchedIntermittency/Frozen/Defs/lowerOscillationOrder.lean), [`upperOscillationOrder`](../QuenchedIntermittency/Frozen/Defs/upperOscillationOrder.lean), [`lowerOscExponent`](../ScalarMultifractal/Frozen/Defs/lowerOscExponent.lean), [`upperOscExponent`](../ScalarMultifractal/Frozen/Defs/upperOscExponent.lean) | |
| Theorem 3.1 (Lower bound) | [`dim_lower`](../ScalarMultifractal/Frozen/dim_lower.lean) | |
| Proposition 3.2 (The two-point energy) | [`twoPoint_energy`](../ScalarMultifractal/Frozen/twoPoint_energy.lean) | |
| Theorem 3.3 (Upper bound) | [`dim_upper`](../ScalarMultifractal/Frozen/dim_upper.lean) | |
| Corollary 3.4 (Two-sided bounds) | [`dim_twoSided`](../ScalarMultifractal/Frozen/dim_twoSided.lean) | |
| Theorem 3.5 (Moments down to order one) | [`moments_order_one`](../ScalarMultifractal/Frozen/moments_order_one.lean) | |
| Theorem 3.6 (The pressure at a fixed intensity) | [`pressure_fixed_intensity`](../ScalarMultifractal/Frozen/pressure_fixed_intensity.lean) | |
| Theorem 3.7 (Level sets at every supergradient) | [`levels_supergradient`](../ScalarMultifractal/Frozen/levels_supergradient.lean) | |
| Corollary 3.8 (The quadratic band) | [`levels_quadratic_band`](../ScalarMultifractal/Frozen/levels_quadratic_band.lean) | |
| Theorem 3.9 (Pointwise and mean-square exponents) | [`pointwise_meanSquare_exponents`](../ScalarMultifractal/Frozen/pointwise_meanSquare_exponents.lean) | |
| Theorem 3.10 (The spectrum of the Hölder exponent) | [`holder_spectrum`](../ScalarMultifractal/Frozen/holder_spectrum.lean) | |
| Theorem 3.11 (The parabola of exact levels) | [`thin_levels_parabola`](../ScalarMultifractal/Frozen/thin_levels_parabola.lean) | The rate function and its transform are [`sigmaOneRate`](../ScalarMultifractal/Frozen/Defs/sigmaOneRate.lean) and [`sigmaOneLegendre`](../ScalarMultifractal/Frozen/Defs/sigmaOneLegendre.lean). |
| Theorem 3.12 (Envelopes on $(0,\frac12]$) | [`thin_envelope`](../ScalarMultifractal/Frozen/thin_envelope.lean) | |
| Theorem 3.13 (Negative orders and the smallest cells) | [`thin_negative_orders`](../ScalarMultifractal/Frozen/thin_negative_orders.lean) | |
| Theorem 3.14 (Rates at every divergent height) | [`thin_rates`](../ScalarMultifractal/Frozen/thin_rates.lean) | |
| Theorem 3.15 (Typical points) | [`typical_points`](../ScalarMultifractal/Frozen/typical_points.lean) | |
| Theorem 3.16 (Constancy of the dimensions) | [`dimension_constancy`](../ScalarMultifractal/Frozen/dimension_constancy.lean) | |
| Theorem 3.17 (Curvature) | [`pressure_curvature`](../ScalarMultifractal/Frozen/pressure_curvature.lean) | The variance is [`tiltedLogVariance`](../ScalarMultifractal/Frozen/Defs/tiltedLogVariance.lean). |
| Theorem 3.18 (One realization, every direction) | [`increments_every_direction`](../ScalarMultifractal/Frozen/increments_every_direction.lean) | |
| Corollary 3.19 | [`increments_every_direction_of_AN`](../ScalarMultifractal/Frozen/increments_every_direction_of_AN.lean) | |
| Theorem 3.20 (Path exponents at a fixed intensity) | [`path_exponents_fixed`](../ScalarMultifractal/Frozen/path_exponents_fixed.lean) | |
| Theorem 3.21 (The forced damped scalar) | [`IsForcedScalarSetting`](../ScalarMultifractal/Frozen/Defs/IsForcedScalarSetting.lean), [`IsViscousResolvent`](../ScalarMultifractal/Frozen/Defs/IsViscousResolvent.lean), [`existsUnique_forcedScalarSetting`](../ScalarMultifractal/Frozen/existsUnique_forcedScalarSetting.lean), [`forced_damped_scalar`](../ScalarMultifractal/Frozen/forced_damped_scalar.lean) | The first theorem gives the scalar and its dissipation measure, the second one their properties. |
| Theorem 3.22 (One local dimension) | [`one_local_dimension`](../ScalarMultifractal/Frozen/one_local_dimension.lean) | |
| Theorem 3.23 (Differentiability at one) | [`differentiable_at_one`](../ScalarMultifractal/Frozen/differentiable_at_one.lean) | |

## Statements in the proofs

| Statement | Lean | Remarks |
|---|---|---|
| Lemma 5.1 (Local and global dimensions) | [`localDim_dims`](../ScalarMultifractal/Frozen/localDim_dims.lean) | |
| Lemma 5.2 (Directions of a matrix measure) | [`matrixMeasure_localDim`](../ScalarMultifractal/Frozen/matrixMeasure_localDim.lean) | |
| Lemma 5.3 (Local comparison) | [`localComparison`](../ScalarMultifractal/Dimension/Local/Main.lean) | |
| Lemma 5.4 (Weighted recursion) | [`weighted_recursion`](../ScalarMultifractal/WeightedRecursion/Main.lean) | |
| Lemma 5.5 (One block) | [`block_trace_moment`](../ScalarMultifractal/Frozen/block_trace_moment.lean) | |
| Lemma 5.6 (Expected volume of the exceptional leaves) | [`exceptional_volume_le`](../ScalarMultifractal/ExceptionalLeaves/Volume.lean), [`exists_upperShell_gaussian`](../ScalarMultifractal/ExceptionalLeaves/UpperShells.lean) | |
| Lemma 5.7 (Block fractional moment) | [`block_fractional_moment`](../ScalarMultifractal/Frozen/block_fractional_moment.lean) | |
| Lemma 6.1 (Weighted estimates from the order one) | [`t_wt_moments_of_one_le`](../AnomalousScaling/Ext/Tree/Moments.lean), [`p_wt_children_of_one_le`](../AnomalousScaling/Weighted/Children/Insertion.lean), [`exists_badError_child_split_of_one_le`](../AnomalousScaling/Weighted/TransferB/BadLemma.lean), [`exists_weighted_child_split_of_one_le`](../AnomalousScaling/Weighted/Split/Lemma.lean), [`exists_weighted_conditional_sizes_of_one_le`](../AnomalousScaling/Weighted/Sizes/Lemma.lean), [`condLExp_phiWeight_le_phiBarWeight`](../AnomalousScaling/Weighted/Weights/Bounds.lean), [`p_wt_tree_of_one_le`](../AnomalousScaling/Weighted/Tree/Estimate.lean), [`window_moments_of_one_le`](../AnomalousScaling/SecondOrder/Window/Moments.lean), [`second_order_of_one_le`](../AnomalousScaling/Ext/Second/Main.lean), [`one_shell_changes_b_of_one_le`](../AnomalousScaling/FirstOrder/OneShell5/Main.lean), [`local_stability_of_one_le`](../AnomalousScaling/Ext/LocalStab/Main.lean), [`structureFunction_eq_cellAvg_of_pos`](../AnomalousScaling/Prelim/Pullback/Haar.lean) | In `AnomalousScaling`. One theorem for each of the results which are extended to the orders $p\geq1$. |
| Lemma 6.2 (One step below the order two) | [`pressure_recurrence`](../AnomalousScaling/Ext/Step/Recurrence.lean) | In `AnomalousScaling`. |
| Proposition 6.3 (Orders below one) | [`moments_below_one`](../ScalarMultifractal/Frozen/moments_below_one.lean) | |
| Lemma 6.4 (Growth and comparisons) | [`growth_comparisons`](../ScalarMultifractal/Frozen/growth_comparisons.lean) | |
| Proposition 6.5 (Oscillations and increments) | [`oscillations_increments`](../ScalarMultifractal/Frozen/oscillations_increments.lean) | |
| Lemma 6.6 (Windows below the order two) | (a): [`qiwinA_conditional_size_root_of_one_le`](../QuenchedIntermittency/Moments/Window/Max/Root.lean), [`qwindow_max_of_growth`](../QuenchedIntermittency/Ext/Window/Maximal.lean), [`qiwinB2_window_of_growth`](../QuenchedIntermittency/Moments/Window/Spatial/WindowMoment.lean), [`qiscaleB_near_of_growth`](../QuenchedIntermittency/Moments/Scales/Near/Main.lean), [`qiscaleB_monotone_of_growth`](../QuenchedIntermittency/Moments/Scales/Near/Main.lean), [`qisecond_second_moment_of_growth`](../QuenchedIntermittency/Moments/Second/Main.lean), [`qiwinlowB_window_of_one_le`](../QuenchedIntermittency/Window/Lower/Main/Main.lean), [`qwindow_almostMonotone`](../QuenchedIntermittency/Ext/Window/Growth.lean), [`moments_order_one`](../ScalarMultifractal/Frozen/moments_order_one.lean). (b): [`qgood_lower_bound_interior_lt_two`](../QuenchedIntermittency/Ext/Good/Subquadratic.lean) | In `QuenchedIntermittency`, except for `moments_order_one`. Part (a) has one theorem for each of the results which are extended. |
| Lemma 7.1 (Upper rate on compact sets) | [`upper_rate_compact`](../ScalarMultifractal/Levels/Upper/RateCompact.lean) | |
| Lemma 7.2 (Covering) | [`covering_levels`](../ScalarMultifractal/Levels/Upper/Covering.lean) | |
| Lemma 7.3 (Oscillation in a cell) | [`oscillation_cell`](../ScalarMultifractal/Levels/Surfaces/OscillationCell.lean) | |
| Lemma 7.4 (Caccioppoli and Poincaré inequalities in $L^1$) | [`caccioppoli_oscillationOne`](../ScalarMultifractal/Levels/LOne/Caccioppoli.lean), [`oscillationOne_le_tsum_projNorm`](../ScalarMultifractal/Levels/LOne/Poincare.lean) | |
| Proposition 7.5 (One parent) | [`one_parent`](../ScalarMultifractal/Levels/OneParent/Main.lean) | |
| Proposition 7.6 (Tilted measures) | [`exists_tilted_measures`](../ScalarMultifractal/Levels/Tilted/Measures.lean) | |
| Proposition 7.7 (Cumulative level sets in a band) | [`cumulative_levels`](../ScalarMultifractal/Levels/Sets/Cumulative.lean) | |
| Proposition 8.1 (Refined similarity in one realization) | [`refined_similarity`](../ScalarMultifractal/Points/Similarity/Main.lean) | |
| Proposition 9.1 (The trace at negative orders) | [`trace_negative_orders`](../ScalarMultifractal/Thin/Trees/Negative.lean) | |
| Lemma 9.2 (The triangular factor) | [`isDriftedBrownian_qrLog`](../ScalarMultifractal/QR/Law/Main.lean), [`sigmaOne_bounds`](../ScalarMultifractal/QR/Law/Norms.lean) | |
| Lemma 9.3 (The functions $J$ and $K_d$) | [`sigmaOneRate_props`](../ScalarMultifractal/SigmaOne/Rate/Main.lean) | |
| Lemma 9.4 (Rates and bands) | [`sigmaOne_rates`](../ScalarMultifractal/SigmaOne/Law/Main.lean) | |
| Lemma 9.5 (Comparison) | [`exists_cell_comparison`](../ScalarMultifractal/Thin/Block/Comparison.lean) | |
| Lemma 9.6 (One block) | [`exists_block`](../ScalarMultifractal/Thin/Block/Main.lean) | |
| Lemma 9.7 (Survival) | [`exists_measure_survival_compl_le`](../ScalarMultifractal/Thin/Block/Survival.lean) | |
| Lemma 9.8 (Trees of finite height) | [`exists_tree_of_mem_survival`](../ScalarMultifractal/Thin/Block/Tree.lean) | |
| Lemma 9.9 (Infinite trees) | [`infinite_trees`](../ScalarMultifractal/Thin/Trees/Main.lean) | |
| Lemma 9.10 (Covering) | [`covering_partition`](../ScalarMultifractal/Thin/Trees/Covering.lean) | |
| Lemma 9.11 (Consequences of the trees) | [`tree_consequences`](../ScalarMultifractal/Thin/Trees/TreeConsequences.lean) | |
| Lemma 9.12 (Fractional moments) | [`fractional_moments_thin`](../ScalarMultifractal/Thin/Envelope/Fractional.lean) | |
| Proposition 9.13 (Probabilities of small cells) | [`small_cell_prob`](../ScalarMultifractal/Thin/Envelope/SmallCells.lean) | |
| Proposition 9.14 (The right end of the band) | [`cumulative_levels_right_end`](../ScalarMultifractal/Thin/Band/RightEnd.lean) | |
| Proposition 9.15 (No quadratic negative branch) | [`no_quadratic_negative_branch`](../ScalarMultifractal/Thin/Band/Quadratic.lean) | |
| Lemma 9.16 (Mean gradients on balanced cells) | [`exists_mean_gradient`](../ScalarMultifractal/Thin/Rates/Gradient.lean), [`exists_pairMean_ge`](../ScalarMultifractal/Thin/Rates/Increments.lean) | |
| Lemma 10.1 (Local and global dimensions) | [`localDim_globalDims`](../ScalarMultifractal/Typical/Global.lean) | |
| Lemma 10.2 (Cells and balls) | [`localDim_cells`](../ScalarMultifractal/Typical/Address.lean) | |
| Proposition 10.3 (Entropies along the address) | [`isExactDimensional_iff_tendsto_entropy`](../ScalarMultifractal/Typical/Entropy/Averages.lean) | |
| Lemma 10.4 (The energy as an analytic function of the top shells) | [`exists_energy_functional`](../ScalarMultifractal/Constancy/Analytic/Functional.lean) | |
| Definition 10.5 (The property (AN\*)) | [`HasPropertyANStar`](../ScalarMultifractal/Constancy/ANStar/Defs.lean) | |
| Proposition 10.6 (Laws with (AN\*)) | [`ANStar_laws_and_constancy`](../ScalarMultifractal/Constancy/ANStar/Main.lean) | |
| Proposition 10.7 (Stationary laws at a typical point) | [`exists_typical_stationary`](../ScalarMultifractal/Stationary/Laws/Typical.lean) | The attainable laws are [`IsAttainable`](../ScalarMultifractal/Stationary/State/Attainable.lean). |
| Proposition 10.8 (Energy-sampled cells at every height) | [`energy_sampled_cells`](../ScalarMultifractal/Typical/Height/Main.lean) | |
| Lemma 10.9 (Single-cell averages) | [`single_cell_averages`](../ScalarMultifractal/Typical/Fluctuations/Tests.lean) | |
| Lemma 10.10 (Energy and gradient) | [`energy_gradient`](../ScalarMultifractal/Typical/Fluctuations/Energy.lean) | |
| Proposition 10.11 (Fluctuations at slowly growing height) | [`fluctuations_slow_height`](../ScalarMultifractal/Typical/Fluctuations/Clt.lean) | |
| Lemma 11.1 (A dominant slope) | [`dominant_slope`](../ScalarMultifractal/Increments/Direction/DominantSlope.lean) | |
| Proposition 11.2 (Lower bound in one window, in one direction) | [`window_lower_bound`](../ScalarMultifractal/Increments/Direction/Window.lean) | |
| Lemma 11.3 (Cells of height one) | [`height_one_cells`](../ScalarMultifractal/BrownianTree/HeightOne.lean) | |
| Proposition 11.4 | [`viscous_direction_lower`](../ScalarMultifractal/Increments/Viscous/Main.lean) | |
| Proposition 12.1 (Upper rate of the cells) | [`path_exponents_fixed_cells`](../ScalarMultifractal/Paths/Cells/Main.lean) | The theorem contains Theorem 3.20 again, with the same constants $c$ and $\gamma_0$. |
| Lemma 13.1 (The resolvents) | (a): [`ae_tendstoLocallyUniformly_viscousResolvent`](../ScalarMultifractal/Forced/Limit/Main.lean), [`tendsto_cubeFaceGrad`](../ScalarMultifractal/Forced/Limit/FaceGrad.lean). (b), (c): [`forcedScalar_dissipationMeasure`](../ScalarMultifractal/Forced/Measure/Main.lean), [`ae_dissipationMeasure_univ`](../ScalarMultifractal/Forced/Measure/Mass.lean). (d): [`ae_integral_dissipationMeasure_pos`](../ScalarMultifractal/Forced/Measure/Positive.lean) | |
| Lemma 13.2 (One cube with a load) | (a), (b), (c): [`foCube_load`](../ScalarMultifractal/Forced/Cube/Load.lean). (d): [`foCube_gamma`](../ScalarMultifractal/Forced/Cube/Load.lean) | |
| Lemma 13.3 (Slope and excess with a load) | [`viscousResolvent_slope`](../ScalarMultifractal/Forced/Comparison/Resolvent.lean) | |
| Lemma 13.4 (Windows of the forced scalar) | [`forcedScalar_window_moment_le`](../ScalarMultifractal/Forced/Window/Main.lean) | |
| Lemma 13.5 (Lower bound for the forced scalar) | (a): [`viscousResolvent_lowerBound_translate`](../ScalarMultifractal/Forced/Translate/LowerBound.lean). (b): [`forcedScalar_lower_rate`](../ScalarMultifractal/Forced/LowerLimit/Main.lean) | |
| Proposition 13.6 (The dissipation measure of the forced scalar) | [`forcedScalar_measure`](../ScalarMultifractal/Forced/Proposition/Main.lean) | |
| Lemma 13.7 (Local comparison with a source) | [`viscousResolvent_comparison`](../ScalarMultifractal/Forced/Comparison/Resolvent.lean) | |
| Remark 14.1 | not formalized separately | It sketches a second proof. |
| Problem 15.1 (Around the order one) | not formalized | An open problem. |
| Problem 15.2 (Regularity of the pressure) | not formalized | An open problem. |
| Problem 15.3 (Small orders) | not formalized | An open problem. |
| Problem 15.4 (The smallest cells) | not formalized | An open problem. |
| Problem 15.5 (Constancy and positivity) | not formalized | An open problem. |
| Problem 15.6 (The critical Riesz energy) | not formalized | An open problem. |
| Problem 15.7 (Increments beyond $p_\flat$) | not formalized | An open problem. |
| Problem 15.8 (The path at a fixed viscosity) | not formalized | An open problem. |

## Notes on the Lean statements

- **Constants.** Thresholds and constants which the text shares between several theorems, such as $\gamma_B$, $\gamma_{\mathrm{q}}$, $\gamma_{\mathrm{typ}}$ and $c_\flat$, are asserted to exist in each theorem separately. One takes the smallest threshold and the smallest range of orders.
- **Logarithms and dimensions.** The logarithms of moments and masses, the local dimensions and the dimensions of measures and sets take values in $[-\infty,\infty]$, with $\log0=-\infty$. The theorems do not assume in advance that a limit is finite.
- **Theorem 3.20.** The number $\kappa'$ is given by its property in Theorem 3.1 of [the paper on one realization](quenched-intermittency.md), the rate of convergence of the solutions as the viscosity tends to zero, which is part of the Lean statement.
- **Theorem 3.21.** The scalar is the continuous representative of the resolvent at zero viscosity, and $\mu_\theta$ is the limit in probability of $\nu\vert\nabla\theta^\nu\vert^2dx$, tested against smooth functions with compact support. A separate theorem says that such a pair exists and is unique up to events of probability zero.
- **Lemma 6.1 and Lemma 6.6(a).** In the text these lemmas say that a list of earlier results holds for a larger range of orders. In Lean there is one theorem for each result in the list, and no theorem which states the lemma as a whole.
- **Proposition 7.6.** One event of probability one serves all orders $q$ in the interval and all slopes $\xi$. The text has one event for countably many pairs $(q,\xi)$.
- **Lemma 9.6.** The condition on the viscosity is that $\varrho_{r-M'+2}$ is at most a small constant, instead of $1/h$. This is weaker for small $\gamma$.
- **Proposition 9.15.** The proposition is proved for every measure with values in the nonnegative symmetric matrices and for every $\gamma\gt0$. It is a statement about sums of powers.
- **Lemma 9.16.** The factor $\frac12$ in the first estimate is replaced by an arbitrary $\eta\gt0$, and the thresholds depend on $\eta$. The lower bound for the averages of the increments is a separate theorem about functions which are close to affine.
- **Lemma 13.1(b).** The convergence along the sequence $\nu_j$ holds for every continuous function with compact support.
- **Lemma 13.2.** The estimates of (a), (b) and (c) hold with any positive number in place of $\bar{\mathbf{s}}_r$, and the constant depends only on $d$.
- **Lemma 13.3 and Lemma 13.7.** The condition $3^{\gamma b}\leq2$ is not assumed.
- **Lemma 13.5(a).** The cube $U$ may have any center.
