module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryClosedCubeRepresentative
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.SkewConst
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.BallCampanato
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.CampanatoHolder
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicGradientSubmean
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.FluxSubharmonic
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.EnergyMinimality
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-!
# Regularity for continuous coefficients, for *Lagrangian intermittency*

Public imports, for `LagrangianIntermittency`, of the regularity theory of the Superdiffusion library for
equations with continuous coefficients. No statement is repeated here. The imports are used for two
results: weak solutions have continuous representatives, up to the boundary of a cube, and their gradients
satisfy estimates of Campanato type (by freezing of the coefficients and harmonic replacement). All names
are in `Algsuperdiff.StochasticProcess.Common` (namespace `…Regularity.Freezing`, `…Regularity.Ported`,
or `…DivergenceForm`) unless qualified.

Freezing (`Common.Regularity.Freezing`):

* `BoundaryClosedCubeRepresentative`: `exists_closedCube_representative_continuousCoeff`
  (continuous representative on the closed cube).
* `BoundaryFreezingRadius`: `exists_boundary_freezing_radius`, `normalizedFrozenCoeff` radius
  and ellipticity lemmas `exists_isEllipticFieldOn_of_symmPart_eq_of_isCompact`.
* `InteriorContinuity`: `continuousOn_of_weakSolution_continuousCoeff`,
  `exists_local_holder_representative_of_weakSolution_continuousCoeff`,
  `continuousOn_alphaShiftedResolvent_continuousCoeff`.
* `LocalContrast`: `normalizedFrozenCoeff`, `isEllipticMatrix_normalizedFrozenCoeff`,
  `exists_ball_coefficientIdentityDistanceLE_normalizedFrozenCoeff`.
* `SkewConst`: `isScalarForcedWeakSolution_sub_skew_const` (a constant skew part drops out of the
  weak form).

Campanato and harmonic lemmas (`Common.Regularity.Ported`):

* `BallCampanato`: `smallContrastCampanatoRadius`, `smallContrastCampanatoConstant`,
  `ballCampanatoBound_of_interiorGradient`.
* `CampanatoHolder`: `local_holder_smallContrastCampanatoRepresentative`,
  `continuousOn_smallContrastCampanatoRepresentative`.
* `HarmonicReplacement`: `exists_unitHarmonicReplacement_euclideanBall`,
  `exists_unitHarmonicReplacement_withGradient`.
* `HarmonicGradientSubmean`: sub-mean-value property of the squared gradient of a harmonic
  function (`normalizedIntegral_vecNormSq_euclideanGradient_mono`).
* `FluxSubharmonic`: `sphereAverage_mono_of_laplacian_nonneg`.
* `EnergyMinimality`: `integral_vecDot_grad_self_le_of_isUnitWeaklyHarmonicOn` (energy
  minimality of the harmonic replacement).

Divergence form (`Common.DivergenceForm`, namespace `DivergenceFormProcess.Form`):

* `ScalarWeakSolution`: `IsScalarForcedWeakSolution` and
  `isScalarForcedWeakSolution_sub_alpha_mul_of_isAlphaShiftedWeakSolution`.
* `ZeroTraceSobolev`: `ZeroTraceSobolev.exists_h10Function` and the `H¹₀` bound
  `ZeroTraceSobolev.norm_toL2_le`.
-/
