module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# A zero budget for selected branches

If the sum of the unconditional moment budgets is zero, every multiplier
with positive selected profile vanishes almost surely.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- A zero branch budget stays zero after conditioning. -/
theorem tree_conditional_branch_budget_eq_zero {Ω ι : Type*} [Fintype ι]
    {m g : MeasurableSpace Ω} {μ : @Measure Ω m} {p : ℝ} (hp : 0 < p)
    {f profile : ι → Ω → ℝ≥0∞} (hprofile : ∀ i ω, profile i ω ≠ 0)
    (hzero : ∑ i, eLpNorm (fun ω ↦ f i ω * profile i ω) (ENNReal.ofReal p) μ = 0) :
    ∀ᵐ ω ∂μ, ∑ i, profile i ω * μ⁻[fun η ↦ f i η ^ p | g] ω ^ p⁻¹ = 0 := by
  classical
  have H (i : ι) : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ f i η ^ p | g] ω = 0 := by
    have h : eLpNorm (fun ω ↦ f i ω * profile i ω) (ENNReal.ofReal p) μ = 0 := by
      apply nonpos_iff_eq_zero.mp
      rw [← hzero]
      exact Finset.single_le_sum (f := fun i ↦ eLpNorm (fun ω ↦ f i ω * profile i ω)
        (ENNReal.ofReal p) μ) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have h' := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').1 h
    have hpow : (fun η ↦ f i η ^ p) =ᵐ[μ] 0 := by
      filter_upwards [h'] with ω he
      change f i ω * profile i ω = 0 at he
      rw [(mul_eq_zero.mp he).resolve_right (hprofile i ω), ENNReal.zero_rpow_of_pos hp]
      rfl
    filter_upwards [condLExp_congr_ae (mΩ := g) hpow] with ω hw
    simpa only [condLExp_zero, Pi.zero_apply] using hw
  filter_upwards [ae_all_iff.2 H] with ω h
  simp only [h, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp), mul_zero, Finset.sum_const_zero]

end AnomalousScaling.Weighted
