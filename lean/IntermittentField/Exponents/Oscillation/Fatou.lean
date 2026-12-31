module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Fatou along a sequence (helper for Step 1 of Lemma 8.5)
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- Fatou along a sequence: an a.e. limit of functions whose integrals are eventually bounded by a convergent
sequence has integral at most the limit. -/
theorem exosc_fatou {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞}
    (hf : ∀ j, AEMeasurable (f j) μ) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω) atTop (𝓝 (g ω)))
    {B : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hB : Tendsto B atTop (𝓝 L)) (hle : ∀ᶠ j in atTop, ∫⁻ ω, f j ω ∂μ ≤ B j) :
    ∫⁻ ω, g ω ∂μ ≤ L := by
  calc ∫⁻ ω, g ω ∂μ = ∫⁻ ω, liminf (fun j ↦ f j ω) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun ω h ↦ h.liminf_eq.symm)
    _ ≤ liminf (fun j ↦ ∫⁻ ω, f j ω ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ liminf B atTop := liminf_le_liminf hle
    _ = L := hB.liminf_eq

end IntermittentField
