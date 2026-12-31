module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.sepChaos
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.tensorC_chat_eq_one_and_tensorH_chat_eq_zero

/-! Proof of `MatrixChaos.det_sepChaos`: Proposition 4.3(i), first sentence: for `𝖢 = Ĉ` the
separable chaos `E_t(x)` has determinant `1` almost surely. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(i), first sentence: `E_t(x) ∈ SL(d)` if `𝖢 = Ĉ`. -/
theorem det_sepChaos (hd : 2 ≤ d) (_hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, (sepChaos hX β t x ω).det = 1 := by
  have h := Brownian.ae_det_dyadicLimit hd (hX.isSlBrownian_apply hk₀1 x) β t
    (sepChaos_spec hX β t x).1
  simpa only [tensorC_chat_eq_one_and_tensorH_chat_eq_zero.2, mul_zero, zero_mul, neg_zero,
    zero_div, Real.exp_zero] using h

end MatrixChaos.Provider
