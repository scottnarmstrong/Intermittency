module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_neg_fderiv_fderiv_apply_zero
import MatrixChaos.Composition.Law.Jacobian.Limit
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! Proof of `MatrixChaos.identDistrib_compE_brownianSL`: the `L²` limit `E` of the transposed
backward Jacobians (`tendsto_compEulerBack`) has the law of `𝐅` (`Composition/Law/Jacobian`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(iii), (e.comp.onepoint), last part: `E_t(x)` has the law of `𝐅_{γ t}`
(`𝐅` driven by any Brownian motion `G'` on `sl(d)` with covariance `Ĉ`). -/
theorem identDistrib_compE_brownianSL (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2))
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => compE φ 0 t ω x) (brownianSL hG' (Real.toNNReal γ * t)) P P' := by
  simpa only [tsub_zero] using identDistrib_brownianSL_of_tendstoInL2_jacobian hd hQ hW
    (IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero hd hQ) hγ.le zero_le x
    (tendsto_compEulerBack hd hQ hW continuous_const hφ zero_le x).2 hG'

end MatrixChaos.Provider
