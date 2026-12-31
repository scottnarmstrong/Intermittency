module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Noise

/-! # The probability of a pattern in finitely many cells

A pattern prescribes in each of finitely many cells the number of points and a set of local
variables for each of them. Its probability is a finite product, and it is positive as soon as the
prescribed sets have positive measure. The empty pattern is the event that a box holds no
points. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

variable {κ Y : Type*}

/-- The configurations with exactly `k c` points in the cell `c ∈ s`, the `i`-th of which has its
local variable in `A c i`. -/
@[expose] def cellPattern (s : Finset κ) (k : κ → ℕ) (A : κ → ℕ → Set Y) : Set (Config κ Y) :=
  {η | ∀ c ∈ s, (η c).1 = k c ∧ ∀ i < k c, (η c).2 i ∈ A c i}

private theorem cellPattern_eq (s : Finset κ) (k : κ → ℕ) (A : κ → ℕ → Set Y) :
    cellPattern s k A = Set.pi s fun c ↦ {k c} ×ˢ Set.pi (Finset.range (k c)) (A c) := by
  ext η
  simp [cellPattern, Set.mem_pi]

variable [MeasurableSpace Y]

theorem measurableSet_cellPattern (s : Finset κ) (k : κ → ℕ) {A : κ → ℕ → Set Y}
    (hA : ∀ c i, MeasurableSet (A c i)) : MeasurableSet (cellPattern s k A) := by
  rw [cellPattern_eq]
  exact .pi s.countable_toSet fun c _ ↦ (measurableSet_singleton _).prod
    (.pi (Finset.countable_toSet _) fun i _ ↦ hA c i)

theorem noise_cellPattern (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] (s : Finset κ)
    (k : κ → ℕ) {A : κ → ℕ → Set Y} (hA : ∀ c i, MeasurableSet (A c i)) :
    noise lam ν (cellPattern s k A) =
      ∏ c ∈ s, poissonMeasure (lam c) {k c} * ∏ i ∈ Finset.range (k c), ν (A c i) := by
  rw [cellPattern_eq, noise, Measure.infinitePi_pi _ fun c _ ↦ (measurableSet_singleton _).prod
    (.pi (Finset.countable_toSet _) fun i _ ↦ hA c i)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ hA c i]

/-- A pattern of sets of positive measure has positive probability. -/
theorem noise_cellPattern_pos (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν]
    (s : Finset κ) (k : κ → ℕ) {A : κ → ℕ → Set Y} (hA : ∀ c i, MeasurableSet (A c i))
    (hlam : ∀ c ∈ s, 0 < lam c) (hpos : ∀ c ∈ s, ∀ i < k c, ν (A c i) ≠ 0) :
    0 < noise lam ν (cellPattern s k A) := by
  rw [noise_cellPattern lam ν s k hA, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  refine fun c hc ↦ mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i hi ↦
    hpos c hc i (Finset.mem_range.1 hi))
  rw [poissonMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
  have : (0 : ℝ) < lam c := hlam c hc
  positivity

/-- The probability that finitely many cells hold no point. -/
theorem noise_empty (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] (s : Finset κ) :
    noise lam ν {η | ∀ c ∈ s, (η c).1 = 0} =
      ENNReal.ofReal (Real.exp (-∑ c ∈ s, (lam c : ℝ))) := by
  have h : {η : Config κ Y | ∀ c ∈ s, (η c).1 = 0} =
      cellPattern s (fun _ ↦ 0) fun _ _ ↦ Set.univ := by
    simp [cellPattern]
  rw [h, noise_cellPattern lam ν s _ fun _ _ ↦ .univ, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp [poissonMeasure_singleton]

end QuenchedIntermittency.ShellGrowth
