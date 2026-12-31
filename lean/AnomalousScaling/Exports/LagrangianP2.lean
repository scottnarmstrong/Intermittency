module

public import Algsuperdiff.Frozen.Section5.InjectionInLInftyV2
public import Algsuperdiff.Frozen.Section5.PercolationGFv2
public import Algsuperdiff.Section5.Support.PercolationScaleV2
public import Algsuperdiff.Section5.Support.LocalizedAssembly
public import Algsuperdiff.Section5.Support.ExitTimeHomogenizationJointEvent
public import Algsuperdiff.Section5.Support.HomogenizedExitTime
public import Algsuperdiff.Section5.Provider.ExitTimeHomogenization
public import Algsuperdiff.Section5.Support.LocalizedTranslation
public import Algsuperdiff.Section5.Support.LocalizedLocality
public import Algsuperdiff.Section5.Support.Translation
public import Algsuperdiff.Section3.Cutoff.Symmetry

/-!
# ABK26 Section 5 for *Lagrangian intermittency*

Public imports, for `LagrangianIntermittency`, of the modules of the Superdiffusion library on Section 5 of
ABK26. No statement is repeated here. Each import, with the place in *Lagrangian intermittency* where it is
used:

* `Algsuperdiff.Frozen.Section5.InjectionInLInftyV2`: `injection_in_L_infty_v2`, ABK26 (5.13) /
  Proposition 5.1 (`07:98`, `10:31`; Lemma 10.3).
* `Algsuperdiff.Frozen.Section5.PercolationGFv2`: `percolation_GF_v2`, Proposition 5.2 with (5.18)
  (`01:521–531` (Proposition 4.5), `07:106–112`).
* `Algsuperdiff.Section5.Support.PercolationScaleV2`: `exists_measurable_scale_ae_crossing_v2`
  (the quantifier order `Creg` before `∀ Cinj` that Proposition 4.5 needs), `percolationScaleTotal`
  and its a.e. crossing property (explicit `Y_i(ε)`).
* `Algsuperdiff.Section5.Support.LocalizedAssembly`: the assembly of the localized error and regularity
  (`localizedError_eq_translateCutoffSample`) behind the explicit `Y`.
* `Algsuperdiff.Section5.Support.ExitTimeHomogenizationJointEvent`: the joint event of the
  exit-time bound (`qEvent` with `goodCubeEvent`, `largeScaleEvent`; `07:86`, `10:3`).
* `Algsuperdiff.Section5.Support.HomogenizedExitTime`: `homogenized_exit_time_bounds`,
  `exitTimeScale` (`τ_n = (3^n)²/σ̄_n`; Lemma 10.3).
* `Algsuperdiff.Section5.Provider.ExitTimeHomogenization`:
  `exit_time_homogenization_on_good_cube` (`‖u − v‖_∞ ≤ C ε τ_n` with `uRep`; Lemma 10.3).
* `Algsuperdiff.Section5.Support.LocalizedTranslation` and
  `Algsuperdiff.Section5.Support.LocalizedLocality`: translation and locality of `Q`
  (`measurableSet_goodCubeEvent_local`; `07:84–90`, Proposition 4.5(b)).
* `Algsuperdiff.Section5.Support.Translation`: `IsDirichletSolutionAt`, the predicates for (5.4)
  and (5.5) (`07:98`, `10:31`).
* `Algsuperdiff.Section3.Cutoff.Symmetry`: `translateCutoffSample`, `negateCutoffSample` and
  `map_translateCutoffSample_cutoffSampleLaw`, `map_negateCutoffSample_cutoffSampleLaw`
  (the `Ξ_i(z)` tail with the factor 2; `01:529`, `07:112`).

*Lagrangian intermittency* also uses the following results of this library:

* `AnomalousScaling.Prelim.Perturb.UnitTransport`: `exists_unitCube_coeffOn_rotCube`;
  `AnomalousScaling.Prelim.HomogDet.Compare`: `exists_fluxComparison_rotCube`;
  `AnomalousScaling.Prelim.HomogDet.Energy`: `exists_coarsePoincare_forced_rotCube`,
  `exists_energy_forced_rotCube`; `AnomalousScaling.Prelim.HomogDet.Caccioppoli`:
  `exists_caccioppoli_rotCube`, `exists_caccioppoli_forced_rotCube`,
  `exists_cubeOscillation_le_besovNegSeminorm` (ABK26 (C.14) with `s = 1`, `p = q = 2`, as used in
  *The intermittent field* `09-two-levels.tex:303`);
  `AnomalousScaling.Prelim.HomogDet.HarmonicApprox`: `exists_harmonicApprox_rotCube`;
  `AnomalousScaling.Prelim.HomogDet.FluxResponse`: `exists_fluxResponse_forced_rotCube`;
  `AnomalousScaling.Prelim.HomogDet.ExcessDecay`: `exists_excessDecay_rotCube`;
  `AnomalousScaling.Prelim.HomogDet.CompareLaplacian`: `exists_comparison_rotCube`;
  `AnomalousScaling.Prelim.HomogDet2.ZeroTrace`: `exists_l2_le_dualPairing_rotCube`,
  `exists_l2_le_besovNegSeminorm_rotCube` (ABK26 (C.8)).
* `AnomalousScaling.Prelim.Shared.Ellipticity`:
  `AnomalousScaling.LocalStability.ellipticity_le_of_homogErrorS`.
* `AnomalousScaling.TwoLevel.WindowAB.Poincare`: `AnomalousScaling.TwoLevel.exists_two_poincare`.
* `AnomalousScaling.Frozen.Defs.coeffField` (public import of `Algsuperdiff.Section3.Cutoff.Limit`
  and its closure): `Algsuperdiff.Section3.Cutoff.LowerTailGood`, `lowerTailGood_summable`,
  `ae_lowerTailGood`, and `Algsuperdiff.Section3.Cutoff.coefficientCutoff` with exposed body
  (`coefficientCutoff_apply`).
* `AnomalousScaling.Prelim.Pullback.Environment`: `AnomalousScaling.map_envPull` (law of the
  environment pulled back by `(R, y)` for rotation-invariant `M`) and `rigidPull_coeffField`.
-/
