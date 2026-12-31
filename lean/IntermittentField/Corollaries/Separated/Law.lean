module

public import IntermittentField.Corollaries.Separated.Weights
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # The sampling tree of the separated cells (Corollary 3.7(c), `06:127`)

`sepST`: the sampling tree with a root of scale `n₁` and two children of scale `n₂` with the uniform rule. Its
sampling law is uniform on the triples `(p, c₁, c₂)` with `p ∈ 𝒞_{n₁}(□_{m-2})` and `c₁, c₂ ∈ 𝒞_{n₂}(P)`
(`sepST_law_apply`), and dominates `1/25` of the averaging measure `sepBeta` (`sepBeta_le`). -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Corollaries.Separated

variable {d : ℕ} {n₁ n₂ m : ℤ} {α : ℝ}

/-- The sampling tree with a root of scale `n₁` and two uniform children of scale `n₂`. -/
@[expose] def sepST (d : ℕ) (m n₁ n₂ : ℤ) (h : n₂ < n₁ ∧ n₁ ≤ m - 2) : SamplingTree d 3 where
  outer := m
  root := 0
  parent := fun _ ↦ 0
  parent_root := rfl
  reach_root := fun _ ↦ ⟨1, rfl⟩
  scale := ![n₁, n₂, n₂]
  scale_le := fun v ↦ by fin_cases v <;> simp <;> omega
  scale_lt := fun w hw ↦ by fin_cases w <;> simp_all
  addr := fun _ ↦ none
  addr_root := rfl
  addr_mem := fun _ _ ha ↦ by simp at ha
  addr_sibling := fun _ _ _ _ _ ↦ rfl
  addr_parent := fun _ _ ha ↦ by simp at ha

theorem sepST_buffer (h : n₂ < n₁ ∧ n₁ ≤ m - 2) : (sepST d m n₁ n₂ h).buffer = 0 := by
  simp [SamplingTree.buffer, sepST]

open Classical in
/-- The sampling law of `sepST` is uniform on the triples of cells. -/
theorem sepST_law_apply (h : n₂ < n₁ ∧ n₁ ≤ m - 2) {π : PMF (Fin 3 → Fin d → ℤ)}
    (hπ : (sepST d m n₁ n₂ h).IsSamplingLaw π) (q : Fin 3 → Fin d → ℤ) :
    π q = if q 0 ∈ cellIndex d n₁ (m - 2) ∧
        q 1 - (3 : ℤ) ^ (n₁ - n₂).toNat • q 0 ∈ cellIndex d n₂ n₁ ∧
        q 2 - (3 : ℤ) ^ (n₁ - n₂).toNat • q 0 ∈ cellIndex d n₂ n₁
      then (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ *
        (((3 : ℝ≥0∞)⁻¹ ^ (d * (n₁ - n₂).toNat)) * (3 : ℝ≥0∞)⁻¹ ^ (d * (n₁ - n₂).toNat))
      else 0 := by
  rw [hπ q, Fin.prod_univ_three]
  simp only [SamplingTree.kernel, sepST]
  simp
  split_ifs <;> simp_all [mul_assoc]

/-- The averaging measure is at most `25` times the sampling law. -/
theorem sepBeta_le [NeZero d] (h : n₂ < n₁ ∧ n₁ ≤ m - 2) (hα : α < 1 / 2)
    {π : PMF (Fin 3 → Fin d → ℤ)} (hπ : (sepST d m n₁ n₂ h).IsSamplingLaw π) :
    sepBeta d h.1.le h.2 α ≤ (25 : ℝ≥0∞) • π.toMeasure := by
  classical
  have hpt : ∀ x : Fin 3 → Fin d → ℤ, sepBeta d h.1.le h.2 α {x} ≤ ((25 : ℝ≥0∞) • π.toMeasure) {x} := by
    intro x
    rw [sepBeta_singleton h.1 h.2 x, Measure.smul_apply, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton x), sepST_law_apply h hπ x, smul_eq_mul]
    by_cases hx : x 0 ∈ cellIndex d n₁ (m - 2) ∧ (x 1, x 2) ∈ sepPairs d n₁ n₂ α (x 0)
    · have hc : x 0 ∈ cellIndex d n₁ (m - 2) ∧ x 1 - (3 : ℤ) ^ (n₁ - n₂).toNat • x 0 ∈ cellIndex d n₂ n₁ ∧
          x 2 - (3 : ℤ) ^ (n₁ - n₂).toNat • x 0 ∈ cellIndex d n₂ n₁ := ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp only [hx, hc, and_self, ↓reduceIte]
      set k : ℝ≥0∞ := (Nat.card (sepPairs d n₁ n₂ α (x 0)) : ℝ≥0∞) with hk
      set E : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (d * (n₁ - n₂).toNat) with hE
      have hEE : E * E ≤ 25 * k := by
        have h2 : (3 ^ (d * (n₁ - n₂).toNat)) ^ 2 ≤ 25 * Nat.card (sepPairs d n₁ n₂ α (x 0)) := by
          rw [Nat.card_coe_set_eq]; exact sepPairs_card h.1 hα (x 0)
        have := (Nat.cast_le (α := ℝ≥0∞)).2 h2
        simpa [hE, hk, pow_two] using this
      have hk0 : k ≠ 0 := by
        rw [hk]; exact_mod_cast (card_sepPairs_pos h.1 hα (x 0)).ne'
      have hE0 : E * E ≠ 0 := by rw [hE]; positivity
      have hEt : E * E ≠ ⊤ := ENNReal.mul_ne_top (by simp [hE]) (by simp [hE])
      have hkt : k ≠ ⊤ := ENNReal.natCast_ne_top _
      have he : (3 : ℝ≥0∞)⁻¹ ^ (d * (n₁ - n₂).toNat) = E⁻¹ := by rw [hE, ENNReal.inv_pow]
      have h1 : k⁻¹ ≤ 25 * (E⁻¹ * E⁻¹) := by
        rw [← ENNReal.mul_inv (Or.inl (by simp [hE])) (Or.inl (by simp [hE]))]
        calc k⁻¹ = k⁻¹ * (E * E) * (E * E)⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hE0 hEt, mul_one]
          _ ≤ (k⁻¹ * (25 * k)) * (E * E)⁻¹ := by gcongr
          _ = 25 * (E * E)⁻¹ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hk0 hkt, mul_one]
      rw [he]
      calc (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ * k⁻¹
          ≤ (Nat.card (cellIndex d n₁ (m - 2)) : ℝ≥0∞)⁻¹ * (25 * (E⁻¹ * E⁻¹)) := by gcongr
        _ = _ := by ring
    · simp only [hx, ↓reduceIte]; exact zero_le
  refine Measure.le_iff'.2 fun s ↦ ?_
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  rw [← Measure.tsum_indicator_apply_singleton _ s hs,
    ← Measure.tsum_indicator_apply_singleton ((25 : ℝ≥0∞) • π.toMeasure) s hs]
  exact ENNReal.tsum_le_tsum fun x ↦ Set.indicator_le_indicator (hpt x)

end IntermittentField.Corollaries.Separated
