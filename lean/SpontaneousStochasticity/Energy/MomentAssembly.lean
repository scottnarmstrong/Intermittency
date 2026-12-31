module

public import SpontaneousStochasticity.Energy.BadMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Summing the good and exceptional moments -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory
open scoped ENNReal

/-- Add separate order-64 bounds on the good and exceptional parts.
This also gives the finiteness required by the stationary inverse. -/
theorem block_moment_good_bad {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {S : Set Ω} (hS : MeasurableSet S) {F : Ω → E}
    (hF : AEStronglyMeasurable F μ) {H : Ω → ℝ} (hH : MemLp H 64 μ)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ S → ‖F ω‖ ≤ H ω)
    {B : ℝ≥0∞} (hB : B < ∞) (hbad : eLpNorm (Sᶜ.indicator F) 64 μ ≤ B) :
    MemLp F 64 μ ∧ eLpNorm F 64 μ ≤ eLpNorm H 64 μ + B := by
  have hpt : ∀ᵐ ω ∂μ, ‖S.indicator F ω‖ ≤ ‖H ω‖ := by
    filter_upwards [hgood] with ω hw
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]
      exact (hw h).trans (Real.le_norm_self _)
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact norm_nonneg _
  have hgood' := eLpNorm_mono_ae (p := 64) (hF.indicator hS) hpt
  have hG : MemLp (S.indicator F) 64 μ :=
    memLp_iff.mpr (hgood'.trans_lt hH.eLpNorm_lt_top)
  have he : S.indicator F + Sᶜ.indicator F = F := by
    funext ω
    by_cases h : ω ∈ S <;> simp [h]
  have hsum' := eLpNorm_add_le (f := S.indicator F) (g := Sᶜ.indicator F) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 64)
  rw [he] at hsum'
  exact ⟨he ▸ hG.add (memLp_iff.mpr (hbad.trans_lt hB)),
    hsum'.trans (add_le_add hgood' hbad)⟩

/-- Minkowski on the good event gives the two-quantity bound in the
lower inequality of sections/06-rate.tex:254–257. -/
theorem block_lower_moment_good_bad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S)
    {D G U : Ω → ℝ} (hD : MemLp D 64 μ) (hG : MemLp G 64 μ) (hU : MemLp U 64 μ)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ S → D ω ≤ C * (G ω + η * U ω))
    {B : ℝ≥0∞} (hB : B < ∞) (hbad : eLpNorm (Sᶜ.indicator D) 64 μ ≤ B) :
    eLpNorm D 64 μ ≤ ENNReal.ofReal C *
      (eLpNorm G 64 μ + ENNReal.ofReal η * eLpNorm U 64 μ) + B := by
  have hV : MemLp (C • (G + η • U)) 64 μ := (hG.add (hU.const_smul η)).const_smul C
  have hpt : ∀ᵐ ω ∂μ, ω ∈ S → ‖D ω‖ ≤ (C • (G + η • U)) ω := by
    filter_upwards [hpos, hgood] with ω hp hg
    simpa only [Real.norm_of_nonneg hp, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hg
  refine (block_moment_good_bad hS hD.aestronglyMeasurable hV hpt hB hbad).2.trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]
  apply add_le_add_left
  gcongr
  refine (eLpNorm_add_le (f := G) (g := η • U) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 64)).trans_eq ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hη]

end SpontaneousStochasticity.Energy
