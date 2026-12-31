module

public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Data.Fintype.BigOperators

/-! Proof of `IntermittentField.exists_design`.

The proof uses the cell counts of AnomalousScaling. -/

public section

open AnomalousScaling ProbabilityTheory
open scoped ENNReal

namespace IntermittentField.Provider

variable {d : ℕ}

/-- Designs exist: for all scales `n_j ≤ n_*`, a uniform design with marginal constant `1`. -/
theorem exists_design (r : ℕ) (nstar : ℤ) (n : Fin r → ℤ) (hn : ∀ j, n j ≤ nstar) :
    ∃ D : Design d r, D.ambient = nstar ∧ D.slot = n ∧ D.IsUniform ∧ D.HasMarginalConstant 1 := by
  classical
  let _ (j : Fin r) : Fintype (cellIndex d (n j) nstar) :=
    (finite_cellIndex d (n j) nstar).fintype
  let S : Finset ((j : Fin r) → cellIndex d (n j) nstar) := Finset.univ
  have hS : S.Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨fun j ↦ ⟨0, Proof.recurrence_zero_mem_cellIndex d (n j) nstar⟩⟩
  refine ⟨⟨nstar, n, hn, PMF.uniformOfFinset S hS⟩, rfl, rfl, ⟨S, hS, rfl⟩, le_rfl,
    fun j Q ↦ ?_⟩
  -- The numerator counts the free slot choices, and the denominator also counts slot j.
  let free := ∏ i ∈ Finset.univ.erase j, Fintype.card (cellIndex d (n i) nstar)
  have hfiber (inst : DecidablePred (· ∈ {T : (i : Fin r) → cellIndex d (n i) nstar | T j = Q})) :
      (@Finset.filter _ _ inst S).card = free := by
    have h := Fintype.card_filter_piFinset_eq_of_mem
      (fun i ↦ (Finset.univ : Finset (cellIndex d (n i) nstar))) j (Finset.mem_univ Q)
    rw [Fintype.piFinset_univ] at h
    refine Eq.trans ?_ (h.trans (by simp only [Finset.card_univ, free]))
    congr 1
    ext T
    simp only [S, Finset.mem_filter, Set.mem_ofPred_eq]
  have hcard : S.card = 3 ^ (d * (nstar - n j).toNat) * free := by
    dsimp only [S, free]
    rw [Finset.card_univ, Fintype.card_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow (hn j)]
  dsimp only
  rw [PMF.toOuterMeasure_uniformOfFinset_apply, hfiber, hcard, one_mul]
  apply ENNReal.div_le_of_le_mul
  have hscale : ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (nstar - n j)))) *
      ((3 ^ (d * (nstar - n j).toNat) : ℕ) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (zpow_pos (by norm_num) _).le,
      ← ENNReal.ofReal_one]
    congr 1
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp [Int.toNat_of_nonneg (sub_nonneg.mpr (hn j))]
  rw [Nat.cast_mul, ← mul_assoc, hscale, one_mul]

end IntermittentField.Provider
