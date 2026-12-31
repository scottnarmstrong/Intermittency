module

public import IntermittentField.Corollaries.Separated.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The averaging measure of the separated cells (Corollary 3.7(c), `06:127`)

`sepBeta` is the probability measure on the triples `(p, c₁, c₂)` which averages over `p ∈ 𝒞_{n₁}(□_{m-2})` and,
for each `p`, over the ordered pairs `c ∈ sepPairs p`: `∫ h(q 1, q 2) dβ` is the average in `tendsto_cells_separated`.
It has mass at most `25` times that of the sampling law of the tree with a root of scale `n₁` and two uniform
children of scale `n₂` (`sepBeta_le`), since `|sepPairs p| ≥ 3^{2d(n₁-n₂)}/25`. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Corollaries.Separated

variable {d : ℕ}

/-- The triple `(p, c₁, c₂)` of cell indices. -/
@[expose] def sepQ (p : Fin d → ℤ) (c : (Fin d → ℤ) × (Fin d → ℤ)) : Fin 3 → Fin d → ℤ := ![p, c.1, c.2]

/-- The averaging measure. -/
@[expose] noncomputable def sepBeta (d : ℕ) {n₁ n₂ m : ℤ} (hn : n₂ ≤ n₁) (h₁ : n₁ ≤ m - 2) (α : ℝ) :
    Measure (Fin 3 → Fin d → ℤ) :=
  (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ •
    ∑ p ∈ (finite_cellIndex_of_le h₁).toFinset, (Nat.card (sepPairs d n₁ n₂ α p) : ℝ≥0∞)⁻¹ •
      ∑ c ∈ (sepPairs_finite hn α p).toFinset, Measure.dirac (sepQ p c)

variable {n₁ n₂ m : ℤ} (hn : n₂ < n₁) (h₁ : n₁ ≤ m - 2) {α : ℝ}

include h₁ in
theorem card_cellIndex_pos : 0 < Nat.card (cellIndex d n₁ (m - 2)) := by
  rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow h₁]
  positivity

include hn in
theorem card_sepPairs_pos [NeZero d] (hα : α < 1 / 2) (p : Fin d → ℤ) :
    0 < Nat.card (sepPairs d n₁ n₂ α p) := by
  rw [Nat.card_coe_set_eq]
  have := sepPairs_card hn hα p
  have h0 : 0 < (3 ^ (d * (n₁ - n₂).toNat)) ^ 2 := by positivity
  omega

open Classical in
include hn h₁ in
theorem sepBeta_singleton (x : Fin 3 → Fin d → ℤ) :
    sepBeta d hn.le h₁ α {x} = if x 0 ∈ cellIndex d n₁ (m - 2) ∧ (x 1, x 2) ∈ sepPairs d n₁ n₂ α (x 0)
      then (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ *
        (Nat.card (sepPairs d n₁ n₂ α (x 0)) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have key : ∀ p c, (Measure.dirac (sepQ p c) : Measure (Fin 3 → Fin d → ℤ)) {x} =
      if p = x 0 ∧ c = (x 1, x 2) then 1 else 0 := fun p c ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
    congr 1
    apply propext
    constructor
    · rintro rfl
      exact ⟨rfl, by simp [sepQ]⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> rfl
  unfold sepBeta
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul, key]
  have h3 : ∀ p ∈ (finite_cellIndex_of_le h₁).toFinset,
      (Nat.card (sepPairs d n₁ n₂ α p) : ℝ≥0∞)⁻¹ *
        ∑ c ∈ (sepPairs_finite hn.le α p).toFinset, (if p = x 0 ∧ c = (x 1, x 2) then (1 : ℝ≥0∞) else 0)
      = if x 0 = p then (if (x 1, x 2) ∈ sepPairs d n₁ n₂ α p then
        (Nat.card (sepPairs d n₁ n₂ α p) : ℝ≥0∞)⁻¹ else 0) else 0 := by
    intro p _
    by_cases hp : p = x 0
    · subst hp
      simp [Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    · simp [hp, Ne.symm hp]
  rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
  simp only [Set.Finite.mem_toFinset]
  split_ifs <;> simp_all

include hn h₁ in
theorem sepBeta_integral [NeZero d] (hα : α < 1 / 2) (h : (Fin d → ℤ) × (Fin d → ℤ) → ℝ) :
    ∫ q, h (q 1, q 2) ∂sepBeta d hn.le h₁ α =
      cellAvg (cellIndex d n₁ (m - 2)) fun p ↦
        (∑ᶠ c : sepPairs d n₁ n₂ α p, h c) / Nat.card (sepPairs d n₁ n₂ α p) := by
  classical
  have hI : ∀ p, Integrable (fun q : Fin 3 → Fin d → ℤ ↦ h (q 1, q 2))
      (∑ c ∈ (sepPairs_finite hn.le α p).toFinset, Measure.dirac (sepQ p c)) := fun p ↦
    integrable_finsetSum_measure.2 fun c _ ↦ integrable_dirac (by simp)
  have hk : ∀ p, (Nat.card (sepPairs d n₁ n₂ α p) : ℝ≥0∞)⁻¹ ≠ ⊤ := fun p ↦
    ENNReal.inv_ne_top.2 (by exact_mod_cast (card_sepPairs_pos hn hα p).ne')
  have hC : (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (by exact_mod_cast (card_cellIndex_pos h₁).ne')
  have hin : ∀ p, ∫ q, h (q 1, q 2) ∂(∑ c ∈ (sepPairs_finite hn.le α p).toFinset,
      Measure.dirac (sepQ p c)) = ∑ c ∈ (sepPairs_finite hn.le α p).toFinset, h c := fun p ↦ by
    rw [integral_finsetSum_measure (fun c _ ↦ integrable_dirac (by simp))]
    simp [sepQ]
  unfold sepBeta cellAvg
  rw [integral_smul_measure, integral_finsetSum_measure (fun p _ ↦ (hI p).smul_measure (hk p))]
  simp only [integral_smul_measure, hin, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [finsum_set_coe_eq_finsum_mem (f := fun p : Fin d → ℤ ↦ (∑ᶠ c : sepPairs d n₁ n₂ α p, h c) /
    (Nat.card (sepPairs d n₁ n₂ α p) : ℝ)) (cellIndex d n₁ (m - 2)),
    finsum_mem_eq_finite_toFinset_sum (fun p : Fin d → ℤ ↦ (∑ᶠ c : sepPairs d n₁ n₂ α p, h c) /
    (Nat.card (sepPairs d n₁ n₂ α p) : ℝ)) (finite_cellIndex_of_le h₁), div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [finsum_set_coe_eq_finsum_mem (f := fun c ↦ h c) (sepPairs d n₁ n₂ α p),
    finsum_mem_eq_finite_toFinset_sum (fun c : (Fin d → ℤ) × (Fin d → ℤ) ↦ h c) (sepPairs_finite hn.le α p), div_eq_inv_mul]

include hn h₁ in
theorem sepBeta_isProb [NeZero d] (hα : α < 1 / 2) :
    IsProbabilityMeasure (sepBeta d hn.le h₁ α) := by
  classical
  refine ⟨?_⟩
  have hk : ∀ p, (Nat.card (sepPairs d n₁ n₂ α p) : ℝ≥0∞)⁻¹ *
      (((sepPairs_finite hn.le α p).toFinset.card : ℕ) : ℝ≥0∞) = 1 := fun p ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (sepPairs_finite hn.le α p), ← Nat.card_coe_set_eq]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_sepPairs_pos hn hα p).ne')
      (ENNReal.natCast_ne_top _)
  unfold sepBeta
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one, hk,
    ]
  rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex_of_le h₁), ← Nat.card_coe_set_eq]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_cellIndex_pos h₁).ne')
    (ENNReal.natCast_ne_top _)

end IntermittentField.Corollaries.Separated
