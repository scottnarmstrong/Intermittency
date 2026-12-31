module

public import IntermittentField.Inviscid.MeasureProps.Props.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Elementary `ℝ≥0∞` lemmas for the `L^p` convergence of Step 5

Subadditivity of `x ↦ x^p`, the approximation argument (`ν ↓ 0`, then `δ ↓ 0`), and the passage from
`p = 1` to `p ∈ (0, 1)` on a probability space.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

theorem ivmex_add_rpow_le (x y : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ p ≤ (2 * y) ^ p := ENNReal.rpow_le_rpow (by rw [two_mul]; gcongr) hp.le
      _ = 2 ^ p * y ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (x + y) ^ p ≤ (2 * x) ^ p := ENNReal.rpow_le_rpow (by rw [two_mul]; gcongr) hp.le
      _ = 2 ^ p * x ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ ≤ _ := by gcongr; exact le_self_add

/-- **The `δ`-approximation argument**: if for every small `δ` the quantity `a ν` is bounded by
`c (b_δ ν + e δ)`, with `b_δ → 0` along the filter and `e δ → 0` as `δ ↓ 0`, then `a → 0`. -/
theorem ivmex_tendsto_zero_of_approx {ι : Type*} {F : Filter ι} {a : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {e : ℝ → ℝ≥0∞} (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ b : ι → ℝ≥0∞, Tendsto b F (𝓝 0) ∧
      ∀ ν, a ν ≤ c * (b ν + e δ)) : Tendsto a F (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * e δ < ε / 2 := by
    have := ENNReal.Tendsto.const_mul he (Or.inr hc)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hε2)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 4 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨δ, hδ1, hδ2⟩ := (h1.and h2).exists
  obtain ⟨b, hb, hab⟩ := h δ hδ2.1 hδ2.2
  have hcb := ENNReal.Tendsto.const_mul hb (Or.inr hc)
  rw [mul_zero] at hcb
  filter_upwards [hcb.eventually (gt_mem_nhds hε2)] with ν hν
  calc a ν ≤ c * (b ν + e δ) := hab ν
    _ = c * b ν + c * e δ := mul_add _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hν.le hδ1.le
    _ = ε := ENNReal.add_halves ε

/-- **From `p = 1` to `p ∈ (0, 1)`** on a probability space (Jensen). -/
theorem ivmex_tendsto_rpow_of_one {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filter ι} {G : ι → Ω → ℝ≥0∞} (hG : ∀ ν, AEMeasurable (G ν) P)
    (h1 : Tendsto (fun ν ↦ ∫⁻ ω, G ν ω ∂P) F (𝓝 0))
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : Tendsto (fun ν ↦ ∫⁻ ω, G ν ω ^ p ∂P) F (𝓝 0) := by
  have := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos hp] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ ↦ bot_le) fun ν ↦
    ivprop_lintegral_rpow_le (hG ν) hp hp1

end IntermittentField
