module

public import IntermittentField.Exponents.Joining.Copy.Shell
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# The conditional Jensen inequality before the conditioning is removed

`sections/06-pressure.tex:119` (proof of Proposition 6.5(a), Step 2): "given `𝒢` the variables `S^♭_{w,a}` and
`M(U_*; v)` are independent, and the conditional Jensen inequality with `p/t < 1`, taken before the conditioning is
removed". For the conditional copy `(ω, ω')` of *The intermittent field* (`exjLaw`), `S ≥ 0` with `E[S | 𝒢] ≤ κ` on
`G ∈ 𝒢`, `H ≥ 0` and `0 < q ≤ 1`: `E[1_G(ω) S(ω)^q H(ω')] ≤ E[1_G(ω) κ(ω)^q H(ω')]`. The case `q = 1` is *The
intermittent field*'s `exjLaw_cond_le_var`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Window

/-- The conditional Jensen inequality for the concave power `q ∈ (0, 1]`: `E[S^q | 𝒢] ≤ E[S | 𝒢]^q`. -/
theorem condLExp_rpow_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀} (hm : m ≤ m₀)
    [IsProbabilityMeasure μ] {S : Ω → ℝ≥0∞} (hS : AEMeasurable S μ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ ω ∂μ, condLExp m μ (fun x ↦ S x ^ q) ω ≤ condLExp m μ S ω ^ q := by
  rcases hq1.eq_or_lt with rfl | hlt
  · simp
  have h := Weighted.wtCondLExp_holder hm (hS.pow_const q) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (Real.HolderConjugate.conjExponent ((one_lt_inv₀ hq).2 hlt))
  simpa only [mul_one, ENNReal.one_rpow, condLExp_const hm μ, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne',
    ENNReal.rpow_one, one_div, inv_inv] using h

variable {d : ℕ}

/-- If `E[S | 𝒢] ≤ κ` on `G`, then `E[S^q | 𝒢] ≤ κ^q` on `G`, for the completed law of the shells. -/
theorem condLExp_rpow_le_of_le (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {G : Set (ℤ → ShellField d)}
    {κ S : (ℤ → ShellField d) → ℝ≥0∞} (hS : Measurable S) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hc : ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) S ω ≤ κ ω) :
    ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (fun η ↦ S η ^ q) ω ≤ κ ω ^ q := by
  have hle : sigmaGT M l ⊔ sigmaLE M l Qᶜ ≤ completedSigma M :=
    sup_le (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
      (sigmaLE_le_completedSigma M _ _)
  filter_upwards [hc, condLExp_rpow_le hle (hS.mono (pi_le_completedSigma M) le_rfl).aemeasurable hq hq1]
    with ω h1 h2 hω
  exact h2.trans (ENNReal.rpow_le_rpow (h1 hω) hq.le)

/-- **The probabilistic step.** For the conditional copy `(ω, ω')` given `𝒢`, a nonnegative `S` with `E[S | 𝒢] ≤ κ` on
`G ∈ 𝒢`, `κ` being `𝒢`-measurable, `H ≥ 0` and `0 < q ≤ 1`: `E[1_G S(ω)^q H(ω')] ≤ E[1_G κ(ω)^q H(ω')]`. -/
theorem exjLaw_cond_rpow_le (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {G : Set (ℤ → ShellField d)}
    (hG : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G) {κ S H : (ℤ → ShellField d) → ℝ≥0∞}
    (hκ : Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] κ) (hS : Measurable S) (hH : Measurable H)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hc : ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) S ω ≤ κ ω) :
    ∫⁻ p, G.indicator (fun ω ↦ S ω ^ q) p.1 * H p.2 ∂exjLaw M l Q ≤
      ∫⁻ p, G.indicator (fun ω ↦ κ ω ^ q) p.1 * H p.2 ∂exjLaw M l Q :=
  exjLaw_cond_le_var M l Q hG (hκ.pow_const q) (hS.pow_const q) hH (condLExp_rpow_le_of_le M l Q hS hq hq1 hc)

end ScalarMultifractal.Oscillation.Window
