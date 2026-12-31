module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Assembling the drift and normalized size expansions

AZ 09:454 and 09:466. The shell factors are outside-measurable, so
multiplication by them leaves the pure indices unchanged.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- Adjoining the constant one to an expansion and multiplying by a count
expansion and an outside shell coefficient gives the drift majorant. -/
theorem exists_twoLevel_drift_product {Ω Atom ι κ : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] [Countable κ] {μ : @Measure Ω m} [IsProbabilityMeasure μ]
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {X Y F Z : Ω → ℝ≥0∞} {j k : ℕ} (hout : out ≤ m) (hF : Measurable[out] F)
    (EX : Expansion (m := m) ι μ out ce error X)
    (EY : Expansion (m := m) κ μ out ce error Y)
    (hEX : ∀ i, (EX.index i).Admissible j 1)
    (hEY : ∀ i, (EY.index i).Admissible k 0)
    (hZ : ∀ᵐ ω ∂μ, Z ω ≤ F ω * (X ω * (1 + Y ω))) :
    ∃ E : Expansion (m := m) (Unit × (ι × (Unit ⊕ κ))) μ out ce error Z,
      (∀ i, (E.index i).Admissible (j + k) 1) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
        E.norm CX rad q ≤ eLpNorm F (2 * q) μ *
          (EX.norm CX rad (2 * (2 * q)) * (1 + EY.norm CX rad (2 * (2 * q)))) := by
  let Eone : Expansion (m := m) Unit μ out ce error (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  let A := Eone.add EY
  let B := EX.mul A le_rfl le_rfl
  let EF : Expansion (m := m) Unit μ out ce error F := Expansion.ofOutside hF
  let D := EF.mul B le_rfl le_rfl
  let E : Expansion (m := m) (Unit × (ι × (Unit ⊕ κ))) μ out ce error Z :=
    ⟨D.coeff, D.measurable_coeff, D.index, by
      filter_upwards [hZ, D.dominates] with ω hz hd
      exact hz.trans hd⟩
  have hA : ∀ i, (A.index i).Admissible k 0 :=
    Eone.admissible_add EY (fun _ ↦ ⟨Nat.zero_le _, le_rfl,
      fun _ h ↦ (List.not_mem_nil h).elim⟩) hEY
  have hB (i : ι × (Unit ⊕ κ)) : (B.index i).Admissible (j + k) 1 :=
    EX.admissible_mul A le_rfl le_rfl (add_le_add (hEX i.1).1 (hA i.2).1)
      (add_le_add (hEX i.1).2.1 (hA i.2).2.1) (hEX i.1).2.2 (hA i.2).2.2
  refine ⟨E, fun i ↦ ?_, ?_⟩
  · exact EF.admissible_mul B le_rfl le_rfl (by change 0 + _ ≤ _; simpa only [zero_add] using (hB i.2).1)
      (by change 0 + _ ≤ _; simpa only [zero_add] using (hB i.2).2.1)
      (fun _ hj ↦ (List.not_mem_nil hj).elim) (hB i.2).2.2
  intro CX rad q hq hqt
  have hq₂ : 1 ≤ 2 * q := hq.trans (le_mul_of_one_le_left' one_le_two)
  have ht₂ : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hqt
  have hOne : Eone.norm CX rad (2 * (2 * q)) = 1 := by
    have hr : 1 ≤ 2 * (2 * q) := hq₂.trans (le_mul_of_one_le_left' one_le_two)
    dsimp only [Eone]
    rw [Expansion.norm_ofOutside, eLpNorm_const _ (zero_lt_one.trans_le hr).ne' (NeZero.ne μ)]
    simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  change D.norm CX rad q ≤ _
  refine (EF.norm_mul_le B le_rfl le_rfl hout CX rad hq hqt).trans ?_
  rw [Expansion.norm_ofOutside]
  refine mul_le_mul' le_rfl ((EX.norm_mul_le A le_rfl le_rfl hout CX rad hq₂ ht₂).trans_eq ?_)
  rw [Expansion.norm_add, hOne]

/-- The normalized size has one rate-one contribution, the drift. Its
other contributions use the rate-zero expansions of Step 1 and Step 2. -/
theorem exists_twoLevel_size_sum {Ω Atom ι κ ζ ψ : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] [Countable κ] [Countable ζ] [Countable ψ] {μ : @Measure Ω m}
    {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {X Y P D G F Z : Ω → ℝ≥0∞} {c : ℝ≥0∞} {k : ℕ}
    (hout : out ≤ m) (hG : Measurable[out] G) (hF : Measurable[out] F)
    (EX : Expansion (m := m) ι μ out ce error X) (EY : Expansion (m := m) κ μ out ce error Y)
    (EP : Expansion (m := m) ζ μ out ce error P) (ED : Expansion (m := m) ψ μ out ce error D)
    (hX : ∀ i, (EX.index i).Admissible k 1) (hY : ∀ i, (EY.index i).Admissible k 1)
    (hP : ∀ i, (EP.index i).Admissible k 1) (hD : ∀ i, (ED.index i).Admissible k 1)
    (hZ : ∀ᵐ ω ∂μ, Z ω ≤ X ω + G ω + Y ω + F ω * P ω + c * D ω) :
    ∃ E : Expansion (m := m) ((((ι ⊕ Unit) ⊕ κ) ⊕ (Unit × ζ)) ⊕ ψ) μ out ce error Z,
      (∀ i, (E.index i).Admissible k 1) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
        E.norm CX rad q ≤ EX.norm CX rad q + eLpNorm G q μ + EY.norm CX rad q +
          eLpNorm F (2 * q) μ * EP.norm CX rad (2 * q) + c * ED.norm CX rad q := by
  let EG : Expansion (m := m) Unit μ out ce error G := Expansion.ofOutside hG
  let EF : Expansion (m := m) Unit μ out ce error F := Expansion.ofOutside hF
  let P' := EF.mul EP le_rfl le_rfl
  let D' := ED.mulOutside (Z := fun _ ↦ c) measurable_const
  let H := ((((EX.add EG).add EY).add P').add D')
  let E : Expansion (m := m) ((((ι ⊕ Unit) ⊕ κ) ⊕ (Unit × ζ)) ⊕ ψ) μ out ce error Z :=
    ⟨H.coeff, H.measurable_coeff, H.index, by
      filter_upwards [hZ, H.dominates] with ω hz hh
      exact hz.trans hh⟩
  have hEG (i : Unit) : (EG.index i).Admissible k 1 :=
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ h ↦ (List.not_mem_nil h).elim⟩
  have hP' (i : Unit × ζ) : (P'.index i).Admissible k 1 :=
    EF.admissible_mul EP le_rfl le_rfl (by change 0 + _ ≤ _; simpa only [zero_add] using (hP i.2).1)
      (by change 0 + _ ≤ _; simpa only [zero_add] using (hP i.2).2.1)
      (fun _ hj ↦ (List.not_mem_nil hj).elim) (hP i.2).2.2
  refine ⟨E, (((EX.add EG).add EY).add P').admissible_add D'
    (((EX.add EG).add EY).admissible_add P'
      ((EX.add EG).admissible_add EY (EX.admissible_add EG hX hEG) hY) hP') hD, ?_⟩
  intro CX rad q hq hqt
  change H.norm CX rad q ≤ _
  dsimp only [H]
  simp only [Expansion.norm_add, EG, Expansion.norm_ofOutside]
  have hPnorm := EF.norm_mul_le EP le_rfl le_rfl hout CX rad hq hqt
  rw [Expansion.norm_ofOutside] at hPnorm
  exact add_le_add (add_le_add le_rfl hPnorm) (ED.norm_mulOutside_const_le hout c CX rad q)

end AnomalousScaling.Root.Algebra.Expansion
