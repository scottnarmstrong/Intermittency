module

import MatrixChaos.Provider.hasLaw_log_norm_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `hasLaw_log_norm_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:117`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(ii), last sentence: for `e ∈ S^{d-1}`, `log |𝐅_t e|` has the law
`𝒩(a t, b t)` and `E[|𝐅_t e|^p] = e^{A_d(p) t}` for every real `p`. -/
theorem hasLaw_log_norm_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (euclidNorm (brownianSL hG t ω *ᵥ e)))
        (gaussianReal (aHat d * t) (Real.toNNReal (bHat d * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (brownianSL hG t ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (brownianSL hG t ω *ᵥ e) ^ p ∂P = Real.exp (chatAExp d p * t) :=
  by exact MatrixChaos.Provider.hasLaw_log_norm_brownianSL hd hG he t

end MatrixChaos
