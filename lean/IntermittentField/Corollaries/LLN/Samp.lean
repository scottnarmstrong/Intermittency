module

public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.SamplingTree_kernel
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
public import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The sampling tree of two uniform children (Corollary 3.12(a), `06:154`)

`llnTree m n h` has the root `0` of scale `m - 2` (cell `□_{m-2}`) and two children of scale `n < m - 2` with
the uniform rule. The law of its sampled cells is uniform on `{0} × 𝒞_n(□_{m-2})²`
(`llnPi_apply`), so an expectation against it is the average over the pairs of cells
(`tsum_llnPi`). -/

public section

open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Corollaries.LLN

variable {d : ℕ}

/-- The sampling tree with a root of scale `m - 2` and two uniform children of scale `n`. -/
@[expose] def llnTree (d : ℕ) (m n : ℤ) (h : n < m - 2) : SamplingTree d 3 where
  outer := m
  root := 0
  parent := fun _ ↦ 0
  parent_root := rfl
  reach_root := fun v ↦ ⟨1, rfl⟩
  scale := fun v ↦ if v = 0 then m - 2 else n
  scale_le := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · simp [hv]; omega
  scale_lt := fun w hw ↦ by simp [hw, h]
  addr := fun _ ↦ none
  addr_root := rfl
  addr_mem := fun w a ha ↦ by simp at ha
  addr_sibling := fun _ _ _ _ _ ↦ rfl
  addr_parent := fun w a ha ↦ by simp at ha

theorem llnTree_buffer {m n : ℤ} (h : n < m - 2) : (llnTree d m n h).buffer = 0 := by
  simp [SamplingTree.buffer, llnTree]


open Classical in
/-- The law of the sampled cells of `llnTree`: uniform on the pairs of cells under the root. -/
theorem llnPi_apply {m n : ℤ} (h : n < m - 2) {π : PMF (Fin 3 → Fin d → ℤ)}
    (hπ : (llnTree d m n h).IsSamplingLaw π) (q : Fin 3 → Fin d → ℤ) :
    π q = if q 0 = 0 ∧ q 1 ∈ cellIndex d n (m - 2) ∧ q 2 ∈ cellIndex d n (m - 2) then
      ((3 : ℝ≥0∞)⁻¹ ^ (d * (m - 2 - n).toNat)) ^ 2 else 0 := by
  rw [hπ q, Fin.prod_univ_three]
  simp only [SamplingTree.kernel, llnTree]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  simp only [ite_true, h1, h2, ite_false, Fresh.cellIndex_self_eq_singleton, sub_self,
    Int.toNat_zero, mul_zero, pow_zero]
  by_cases h0 : q 0 = 0
  · simp only [h0, true_and, pow_two]
    by_cases h3 : q 1 ∈ cellIndex d n (m - 2) <;> by_cases h4 : q 2 ∈ cellIndex d n (m - 2) <;>
      simp [h3, h4]
  · simp [h0]

/-- The average over a finite set of cells is the sum over its `Finset` divided by the cardinality. -/
theorem cellAvg_eq_sum {C : Set (Fin d → ℤ)} (hC : C.Finite) (f : (Fin d → ℤ) → ℝ) :
    cellAvg C (fun y ↦ f y) = (∑ y ∈ hC.toFinset, f y) / hC.toFinset.card := by
  have := hC.fintype
  rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card C hC]
  congr 1
  exact (Finset.sum_subtype hC.toFinset (p := (· ∈ C)) (fun x ↦ hC.mem_toFinset) f).symm

theorem card_toFinset_cellIndex {m n : ℤ} (h : n ≤ m - 2) :
    ((finite_cellIndex d n (m - 2)).toFinset.card : ℝ) = 3 ^ (d * (m - 2 - n).toNat) := by
  rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n (m - 2)), TwoLevel.ncard_cellIndex_eq_pow h]
  push_cast
  rfl

/-- An expectation against the law of the sampled cells of `llnTree` is the average over the pairs
of cells below the root. -/
theorem tsum_llnPi {m n : ℤ} (h : n < m - 2) {π : PMF (Fin 3 → Fin d → ℤ)}
    (hπ : (llnTree d m n h).IsSamplingLaw π) (F : (Fin 3 → Fin d → ℤ) → ℝ) :
    ∑' q, (π q).toReal • F q =
      (((finite_cellIndex d n (m - 2)).toFinset.card : ℝ) ^ 2)⁻¹ *
        ∑ y₁ ∈ (finite_cellIndex d n (m - 2)).toFinset,
          ∑ y₂ ∈ (finite_cellIndex d n (m - 2)).toFinset, F ![0, y₁, y₂] := by
  classical
  set T := (finite_cellIndex d n (m - 2)).toFinset with hT
  have hmem : ∀ y, y ∈ T ↔ y ∈ cellIndex d n (m - 2) := fun y ↦ Set.Finite.mem_toFinset _
  have hw : ((((3 : ℝ≥0∞)⁻¹ ^ (d * (m - 2 - n).toNat)) ^ 2).toReal) = ((T.card : ℝ) ^ 2)⁻¹ := by
    rw [card_toFinset_cellIndex h.le, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp
  have hφ : ∀ q : Fin 3 → Fin d → ℤ, q 0 = 0 → q = ![0, q 1, q 2] := fun q h0 ↦ by
    ext i j
    fin_cases i <;> simp [h0]
  rw [tsum_eq_sum (s := (T ×ˢ T).image fun y ↦ (![0, y.1, y.2] : Fin 3 → Fin d → ℤ))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Prod.ext (by simpa using congrFun hab 1)
      (by simpa using congrFun hab 2)), Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ h₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ h₂ ↦ ?_
    rw [llnPi_apply h hπ, ite_eq_left ⟨rfl, (hmem _).1 h₁, (hmem _).1 h₂⟩, hw, smul_eq_mul]
  · intro q hq
    rw [llnPi_apply h hπ]
    by_cases hc : q 0 = 0 ∧ q 1 ∈ cellIndex d n (m - 2) ∧ q 2 ∈ cellIndex d n (m - 2)
    · exact absurd (Finset.mem_image.2 ⟨(q 1, q 2), Finset.mem_product.2 ⟨(hmem _).2 hc.2.1,
        (hmem _).2 hc.2.2⟩, (hφ q hc.1).symm⟩) hq
    · rw [ite_eq_right hc]; simp

end IntermittentField.Corollaries.LLN
