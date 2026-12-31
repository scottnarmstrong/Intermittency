module

/-!
# Where the results of ABK26 used in *Quenched intermittency* are

This module has no imports and no declarations. It lists the modules which contain the displays (2.15),
(2.54), (2.63), (2.79), (2.82), (2.116), (C.1)–(C.4), (C.8), (C.17), Lemma 2.6 and (A.3)–(A.5) of ABK26.
All of them can be reached through `AnomalousScaling.Exports.ABKInputsP3`. (The numbers are those of
arXiv:2601.22142v2: (A.3)–(A.5) are `e.orlicztailbound.bound`, `e.orlicz.tail.symmetric`, `e.Gamma.sigma`
and Lemmas A.3–A.5; (2.116) is `e.lambda.sensitivity.no.conditions`.)

* (2.15), subadditivity of `𝔍`: `Homogenization.Book.Ch02.Theorems.SubadditivityScaling`
  (`Homogenization.Book.Ch02.responseSubadditivityAndScalingTheory`); on rotated cubes
  `AnomalousScaling.Prelim.HomogDet.Identities`.
* (2.54), monotonicity of `𝓔` in the index and the exponent:
  `Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity`, `…ExponentMonotonicity`
  (`ellipticities_monotone_ordered`), `…ObservableScaleAntitone`; for the objects of AZ
  `AnomalousScaling.Prelim.Defs.Error`.
* (2.63) and Lemma 2.6 (`𝓔` controls `Λ, λ`): `…ErrorComparison.ToLambdas` and `…ToLambdasUpper`
  (`sq_vecNormSq_le_vecDot_bCoarse_mul_vecDot_sigmaStarInvCoarse`); for the objects of AZ
  `AnomalousScaling.Exports.Ellipticity` (`ellipticity_le_of_homogErrorS`).
* (2.79), (2.80), (2.82), the coarse-grained Poincaré inequality and energy estimate with
  right-hand side: `Homogenization.Book.Ch03.Theorems.CoarsePoincareRHS`
  (`Homogenization.Book.Ch03.coarsePoincareRHSTheory`) and `…EnergyRHS`; on rotated cubes
  `AnomalousScaling.Prelim.HomogDet.Energy`.
* (2.116), `λ` sensitivity without conditions: `Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional`
  (`lambda_sensitivity_unconditional`).
* (C.1)–(C.4), the fractional Sobolev, Besov and negative Besov seminorms and their comparison:
  `Homogenization.Besov.Basic`, `Homogenization.Book.Ch01.Theorems.FractionalSobolevVsBesov`,
  `…NegativeBesovLocalize`; for the objects of AZ `AnomalousScaling.Prelim.Defs.Seminorms`.
* (C.8), the negative Besov norm controls `L²` with zero trace:
  `Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.ZeroTraceValue`
  (`cubeBesovDepthSeminorm_two_depth_zero_fluctuation_eq`); on rotated cubes
  `AnomalousScaling.Prelim.HomogDet2.ZeroTrace`.
* (C.17), Lemma C.2 (`B^σ_{2,∞} ⊆ B^t_{2,2}`, gradient to function):
  `Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge.DepthDowngrade`
  (`cubeBesovPartialNormTop_nonneg`) and `Homogenization.Sobolev.Fractional.GagliardoLeBesov`; on a
  cube `AnomalousScaling.Prelim.HomogDet2.FracFromGrad`, `AnomalousScaling.Prelim.HomogDet.Caccioppoli`.
* (A.3)–(A.5), Orlicz `Γ_σ` tails, finite maxima, moments and concentration:
  `Homogenization.Probability.IndependentSums.GammaSigma.Basic`, `…GammaSigma.Operations`,
  `…GammaSigmaConcentration`, `Homogenization.Book.Ch04.Theorems.Concentration`
  (`Homogenization.Book.Ch04.admissiblePsi_gammaSigma`) and
  `Algsuperdiff.Probability.GammaSigmaFiniteTriangle`, `…GaussianMaximum`.
-/
