module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_neg_fderiv_fderiv_apply_zero
import MatrixChaos.Composition.Law.Jacobian.Final
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! Proof of `MatrixChaos.hasLaw_log_norm_compE`: the `L²` limit `E` of the transposed backward Jacobians
(`tendsto_compEulerBack`) has the law of `𝐅` (`Composition/Law/Jacobian`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(iii): for `s ≤ t`, `x` and `e ∈ S^{d-1}`, `log |E_{s,t}(x) e|` has the law
`𝒩(a γ (t - s), b γ (t - s))`, and `E[|E_{s,t}(x) e|^p] = exp(γ A_d(p) (t - s))` for every real
`p`. -/
theorem hasLaw_log_norm_compE (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    HasLaw (fun ω => Real.log (euclidNorm (compE φ s t ω x *ᵥ e)))
        (gaussianReal (aHat d * (γ * ((t : ℝ) - s))) (Real.toNNReal (bHat d * (γ * ((t : ℝ) - s)))))
        P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (compE φ s t ω x *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (compE φ s t ω x *ᵥ e) ^ p ∂P =
          Real.exp (γ * chatAExp d p * ((t : ℝ) - s)) :=
  hasLaw_log_norm_of_tendstoInL2_jacobian hd hQ hW (IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero hd hQ) hγ hst x
    (tendsto_compEulerBack hd hQ hW continuous_const hφ hst x).2 he

end MatrixChaos.Provider
