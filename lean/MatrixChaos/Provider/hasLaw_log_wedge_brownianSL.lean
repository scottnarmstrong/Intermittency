module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chatAExpK
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Lengths.Law.Brownian

/-! Proof of `MatrixChaos.hasLaw_log_wedge_brownianSL`: Proposition 2.6(ii), fixed time: `log |𝐅_t e_1 ∧ ⋯ ∧ 𝐅_t e_k|`
has law `𝒩(a_k t, b_k t)` and its `p`-th moment is `exp(A_d^{(k)}(p) t)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(ii), fixed time: `log |𝐅_t e_1 ∧ ⋯ ∧ 𝐅_t e_k|` has the law
`𝒩(a_k t, b_k t)`, and `E[|𝐅_t e_1 ∧ ⋯ ∧ 𝐅_t e_k|^p] = exp(A_d^{(k)}(p) t)` for every real `p`. -/
theorem hasLaw_log_wedge_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (wedgeNorm fun a => brownianSL hG t ω *ᵥ e a))
        (gaussianReal (aK d k * t) (Real.toNNReal (bK d k * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => wedgeNorm (fun a => brownianSL hG t ω *ᵥ e a) ^ p) P ∧
        ∫ ω, wedgeNorm (fun a => brownianSL hG t ω *ᵥ e a) ^ p ∂P =
          Real.exp (chatAExpK d k p * t) :=
  by
  exact Lengths.brownianSL_wedge_fixed_time hd hG hk hkd he t

end MatrixChaos.Provider
