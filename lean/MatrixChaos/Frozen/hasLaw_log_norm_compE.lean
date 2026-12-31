module

import MatrixChaos.Provider.hasLaw_log_norm_compE
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `hasLaw_log_norm_compE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:246-252`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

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
  by exact MatrixChaos.Provider.hasLaw_log_norm_compE hd hQ hW hγ hφ hst x he

end MatrixChaos
