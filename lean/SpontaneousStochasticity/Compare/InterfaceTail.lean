module

public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.Tail
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Clipping tails and finite moments in the interface's extended norms -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

private theorem comparison_eLpNorm_le_of_rpow_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω) {p M : ℝ} (hp : 0 < p)
    (hi : Integrable (fun ω => Y ω ^ p) μ)
    (hM : (∫ ω, Y ω ^ p ∂μ) ^ (1 / p) ≤ M) :
    MemLp Y (ENNReal.ofReal p) μ ∧ eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M := by
  have hm : AEStronglyMeasurable Y μ := by
    refine ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).comp_aestronglyMeasurable hi.1).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    change (Y ω ^ p) ^ p⁻¹ = Y ω
    rw [← Real.rpow_mul (hY ω), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have h₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have he : ∀ ω, ‖Y ω‖ = Y ω := fun ω => Real.norm_of_nonneg (hY ω)
  have hmem := (integrable_norm_rpow_iff hm h₀ ENNReal.ofReal_ne_top).mp
    (by simpa only [ENNReal.toReal_ofReal hp.le, he] using hi)
  refine ⟨hmem, ?_⟩
  rw [← ofReal_lpNorm hmem]
  apply ENNReal.ofReal_le_ofReal
  simpa only [lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, he, one_div] using hM

/-- The probability and clipping error bounds retain finite moments at every required order. -/
theorem comparisonTailStmt_holds : Interfaces.Compare.comparisonTailStmt := by
  intro d cstar hd hcstar
  obtain ⟨gamma0, csg, C, hg0, hg032, hcsg, hC, htail⟩ := comparison_tail d cstar hcstar
  refine ⟨C, csg, gamma0, hC, hcsg, hg0, hg032, ?_⟩
  intro gamma c1 hg hsmall P hP ν m h0 hb ψ hψ h B ρ
  obtain ⟨φ, L, heq, _, hL⟩ := comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => heq ht ▸ hψ.2.1 t ht
  have hone : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), φ t = 1 :=
    fun t ht => (heq ht.1).trans (hψ.2.2.1 t ht)
  change Interfaces.Compare.comparisonTailBounds P gamma c1 ρ C csg B
    (Interfaces.Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0))
  rw [clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq]
  intro p hp hp64
  have hρ : ρ = comparisonRadius hd := rfl
  obtain ⟨hprob, hi, hnorm⟩ := htail gamma hg hsmall P hP ν m c1 hb.2.2.1 hb.2.2.2.1
    h0 hb.2.2.2.2.2.1 hb.2.2.2.2.1 (comparisonBlock_quarter hb)
    hd φ hL.continuous hrange hone p hp hp64
  refine ⟨?_, comparison_eLpNorm_le_of_rpow_integral
    (fun _ => matrixFrobeniusNorm_nonneg _) (zero_lt_one.trans_le hp) hi ?_⟩
  · rw [hρ, ← ofReal_measureReal (by finiteness)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [neg_div, neg_mul] using hprob)
  · rw [hρ]
    simpa only [neg_div, neg_mul] using hnorm

end SpontaneousStochasticity.Compare
