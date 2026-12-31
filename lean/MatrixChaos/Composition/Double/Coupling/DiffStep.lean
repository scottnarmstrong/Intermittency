module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Mul
import MatrixChaos.Composition.Moments.Freeze

/-! # One step of the difference recursion

The increment `a₁ D + a₂ N` of the difference recursion has conditional second moment
`≤ 4 K δ (|D|² + W |N|²)` if `E‖a₁‖² ≤ K δ` and `E‖a₂‖² ≤ K δ W` conditionally on the past.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

/-- The conditional second moment of the increment of the difference recursion. -/
theorem couple_lintegral_diff_step {d : ℕ} {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {a₁ a₂ : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {D N : Ω → EuclideanSpace ℝ (Fin d)} {W H : Ω → ℝ≥0∞}
    (h₁m : Measurable fun ω => ‖a₁ ω‖ₑ) (h₂m : Measurable fun ω => ‖a₂ ω‖ₑ)
    (hD : Measurable[𝒢] fun ω => ‖D ω‖ₑ) (hN : Measurable[𝒢] fun ω => ‖N ω‖ₑ)
    (hW : Measurable[𝒢] W) (hH : Measurable[𝒢] H)
    (h₁ : ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢] H' →
      ∫⁻ ω, H' ω * ‖a₁ ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, H' ω * (ENNReal.ofReal (K * δ) * 1) ∂P)
    (h₂ : ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢] H' →
      ∫⁻ ω, H' ω * ‖a₂ ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, H' ω * (ENNReal.ofReal (K * δ) * W ω) ∂P) :
    ∫⁻ ω, H ω * ‖a₁ ω (D ω) + a₂ ω (N ω)‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, H ω * (ENNReal.ofReal (4 * K * δ) * (‖D ω‖ₑ ^ 2 + W ω * ‖N ω‖ₑ ^ 2)) ∂P := by
  have := flowMoment_lintegral_le h𝒢 (le_refl 2) (B := 1) le_rfl hK (hδ := hδ)
    (ξ := fun ω => ‖a₁ ω (D ω) + a₂ ω (N ω)‖ₑ) (J₁ := fun ω => ‖a₁ ω‖ₑ) (J₂ := fun ω => ‖a₂ ω‖ₑ)
    (z₁ := fun ω => ‖D ω‖ₑ) (z₂ := fun ω => ‖N ω‖ₑ) (W₁ := 1) (W₂ := W)
    (S := fun ω => ‖D ω‖ₑ ^ 2 + W ω * ‖N ω‖ₑ ^ 2) (H := H) (fun ω => ?_) h₁m h₂m hD hN
    measurable_const hW hH h₁ h₂ (fun ω => by simp)
  · convert this using 4
    ring_nf
  · simp only [ENNReal.ofReal_one, one_mul]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ContinuousLinearMap.le_opENorm _ _
    · exact ContinuousLinearMap.le_opENorm _ _

/-- The forcing `ρ |X - x| |N|` of the difference recursion is measurable for any `σ`-algebra
making `X` and `N` measurable. -/
theorem couple_measurable_forcing {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {X N : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable[m] X) (hN : Measurable[m] N) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable[m] fun ω => r * ‖X ω - x‖ * ‖N ω‖ := by
  exact (((hX.sub_const x).norm).const_mul r).mul hN.norm

end MatrixChaos
