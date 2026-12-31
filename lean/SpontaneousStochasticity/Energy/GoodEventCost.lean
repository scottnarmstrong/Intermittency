module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energy.ExceptionalCost
import SpontaneousStochasticity.Compare.Radius

/-! # The uniform cost of the block's exceptional event -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Interfaces Interfaces.Energy
open scoped ENNReal

/-- After fixing the tolerance, one width cutoff and one disorder threshold
control the cost of the actual block exceptional event, uniformly in the block.
The hypothesis is the statement of `l.block.good`(tail) (sections/06-rate.tex:264–273). -/
theorem block_good_event_cost_cond (h_tail : Energygood.blockGoodTailStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ cH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
        ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
        IsActiveEnergyBlock γ cstar ν cH m c1 h0 →
        let h := Blocks.blockWidth c1 γ
        let ρ := Interfaces.Compare.comparisonRadius hd
        let G := Energygood.blockGoodEvent P hP ν m h h0 ρ η
        (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
          (P.toMeasure Gᶜ).toReal ^ (1 / 256 : ℝ) ≤ ε := by
  obtain ⟨C, c, csg, gT, hC, hc, hcsg, hgT, hgT32, hT⟩ := h_tail d cstar hd hcstar
  let ρ := Interfaces.Compare.comparisonRadius hd
  have hρ : 0 < ρ := Compare.comparisonRadius_pos_of_dimension hd
  have hb : 0 < csg * ρ ^ 2 := mul_pos hcsg (pow_pos hρ _)
  obtain ⟨cH, hcH, hcH1, H⟩ := block_exceptional_cost_small d hb
  refine ⟨cH, hcH, hcH1, ?_⟩
  intro ε hε
  obtain ⟨gE, hgE, _, HE⟩ := H (mul_pos hc (pow_pos hη 2)) hC.le hε
  refine ⟨min gT gE, lt_min hgT hgE, (min_le_left _ _).trans hgT32, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h ρ' G
  obtain ⟨ha, hc1, hc1H, hh, hh₀, hh₀'⟩ := hact
  have hact1 : IsActiveEnergyBlock γ cstar ν 1 m c1 h0 :=
    ⟨ha, hc1, hc1H.trans hcH1, hh, hh₀, hh₀'⟩
  have ht := hT γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m c1 h0 hact1 η hη hη1
  have ht' : (P.toMeasure Gᶜ).toReal ≤
      C * Real.exp (-(c * η ^ (2 : ℕ)) / γ) +
        Real.exp 1 * Real.exp (-(csg * ρ ^ (2 : ℕ)) / (c1 * Real.sqrt γ)) := by
    have hnonneg : 0 ≤ C * Real.exp (-(c * η ^ (2 : ℕ)) / γ) +
        Real.exp 1 * Real.exp (-(csg * ρ ^ (2 : ℕ)) / (c1 * Real.sqrt γ)) := by positivity
    have ht'' : P.toMeasure Gᶜ ≤ ENNReal.ofReal
        (C * Real.exp (-(c * η ^ (2 : ℕ)) / γ) +
          Real.exp 1 * Real.exp (-(csg * ρ ^ (2 : ℕ)) / (c1 * Real.sqrt γ))) := by
      simpa only [neg_mul] using ht
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'').trans_eq (ENNReal.toReal_ofReal hnonneg)
  have hw : (h : ℝ) ≤ c1 / Real.sqrt γ := by
    rw [div_eq_mul_inv]
    exact Int.floor_le _
  exact HE hc1 hc1H hγ (hsmall.trans (min_le_right _ _)) hw ENNReal.toReal_nonneg ht'

end SpontaneousStochasticity.Energy
