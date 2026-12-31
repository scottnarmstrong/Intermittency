module

public import QuenchedIntermittency.Ext.Upd.Roughest.CellRates
public import QuenchedIntermittency.Ext.Upd.Roughest.HolderForward

/-! # Large-order rates and the forward Hölder comparison

The almost-sure conclusions of Theorem 3.15(a) and the regularity and
constancy bounds of (b), on a single event for all slopes.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- On one conull event, the two order bounds and their large-order limit
hold for every slope, with the regularity lower bound and the constant case.
The supremum of the admissible Hölder exponents is at most the cell exponent. -/
theorem qirough_large_order_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 ≤ roughestExponent ξ hξ ω ∧
        (∀ p : ℝ, 2 ≤ p →
          (p : EReal) * roughestExponent ξ hξ ω ≤ (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ∧
          (p : EReal) - upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
            (p : EReal) * roughestExponent ξ hξ ω + ((d : ℝ) : EReal)) ∧
        Tendsto (fun p : ℝ ↦ upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
            ((p⁻¹ : ℝ) : EReal)) atTop (𝓝 (1 - roughestExponent ξ hξ ω)) ∧
        ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
        ((∃ a : ℝ, ∀ x ∈ cube 0 (-2), inviscidSolution 0 ξ ω x = a) →
          roughestExponent ξ hξ ω = ⊤) ∧
        (∃ hH : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ K : ℝ≥0,
          HolderOnWith K α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))),
          (holderExponent ξ hξ ω hH : EReal) ≤ roughestExponent ξ hξ ω ∧
          holderExponent ξ hξ ω hH ≤ 1)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, Creg, hA, hC, H⟩ := qirough_regular_ae d hd cstar hcstar.1
  refine ⟨γA, Creg, hA, hC, fun γ hγ hγA M hM hrot ↦ ?_⟩
  filter_upwards [H γ hγ hγA M hM hrot] with ω hω ξ hξ
  obtain ⟨hlin, hpos, hreg, hH⟩ := hω ξ hξ
  obtain ⟨horder, hlimit⟩ := qirough_large_order ξ hξ ω
  refine ⟨hpos, horder, hlimit, hreg, qirough_exponent_eq_top_of_constant hξ hlin, hH, ?_, ?_⟩
  · by_contra! h
    obtain ⟨r, hr, hαr⟩ := EReal.lt_iff_exists_real_btwn.1 h
    have hr' : r < holderExponent ξ hξ ω hH := by exact_mod_cast hαr
    unfold holderExponent at hr'
    obtain ⟨α, ⟨hα, -, K, hK⟩, hrα⟩ := exists_lt_of_lt_csSup hH hr'
    have hαr' : (r : EReal) < (α : EReal) := by exact_mod_cast hrα
    exact hr.not_ge (hαr'.le.trans (qirough_exponent_ge_of_holder hξ hlin hα.le hK))
  · exact csSup_le hH fun _ h ↦ h.2.1

end QuenchedIntermittency
