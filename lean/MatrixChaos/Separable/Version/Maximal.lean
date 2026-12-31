module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Finset.Sort

/-! # Doob's tail bound for a continuous nonnegative submartingale -/

public section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem maximal_finite_times {f : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hf : Submartingale f ℱ P) (hn : 0 ≤ f)
    (T : ℝ≥0) (S : Finset ℝ≥0) (hS : ∀ s ∈ S, s ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ s ∈ S, (ε : ℝ) < f s ω} ≤
      ENNReal.ofReal (∫ ω, f T ω ∂P) := by
  let U := insert T S
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  let N := U.card - 1
  have hN : U.card = N + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hU)).symm
  let e := U.orderEmbOfFin hN
  let τ (n : ℕ) : ℝ≥0 := e ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hτ : Monotone τ := fun _ _ hab => e.monotone (min_le_min hab le_rfl)
  let ℱ' : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n => ℱ (τ n), fun _ _ hab => ℱ.mono (hτ hab), fun n => ℱ.le (τ n)⟩
  have hf' : Submartingale (fun n => f (τ n)) ℱ' P :=
    ⟨fun n => hf.stronglyMeasurable _, fun _ _ hab => hf.ae_le_condExp (hτ hab),
      fun n => hf.integrable _⟩
  have hend : τ N = T := by
    have hmax : U.max' hU = T := by
      exact le_antisymm (Finset.max'_le _ _ _ fun s hs =>
        (Finset.mem_insert.1 hs).elim (fun h => h.le) (hS s))
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    simpa only [τ, min_self, e, Nat.add_sub_cancel] using
      (Finset.orderEmbOfFin_last hN (Nat.succ_pos N)).trans hmax
  have hsubset :
      {ω | ∃ s ∈ S, (ε : ℝ) < f s ω} ⊆
        {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k => f (τ k) ω)} := by
    rintro ω ⟨s, hs, hω⟩
    have hsU : s ∈ U := Finset.mem_insert_of_mem hs
    obtain ⟨k, rfl⟩ : s ∈ Set.range e := by
      rwa [Finset.range_orderEmbOfFin]
    have hk : τ k.val = e k := by
      simp only [τ, min_eq_left (Nat.le_of_lt_succ k.isLt), Fin.eta]
    exact hω.le.trans (hk ▸ Finset.le_sup'
      (f := fun n => f (τ n) ω) (Finset.mem_range.mpr k.isLt))
  refine (mul_le_mul_right (measure_mono hsubset) _).trans
    ((maximal_ineq hf' (fun n => hn (τ n)) (ε := ε) N).trans ?_)
  rw [hend]
  exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hf.integrable T)
    (.of_forall (hn T)))

/-- The probability of a strict crossing by time T, multiplied by the threshold, is
bounded by the terminal expectation. The discrete maximal inequality applies on sorted
finite subsets of a countable dense set of times. -/
theorem sepVersion_maximal_tail {f : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hf : Submartingale f ℱ P) (hn : 0 ≤ f)
    (hc : ∀ ω, Continuous fun s => f s ω) (T : ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ s ≤ T, (ε : ℝ) < f s ω} ≤
      ENNReal.ofReal (∫ ω, f T ω ∂P) := by
  classical
  have : Nonempty (Iic T) := ⟨⟨0, bot_le (a := T)⟩⟩
  let q := denseSeq (Iic T)
  let S (n : ℕ) := (Finset.range n).image (fun j => (q j : ℝ≥0))
  let A (n : ℕ) : Set Ω := {ω | ∃ s ∈ S n, (ε : ℝ) < f s ω}
  have hA : Monotone A := by
    rintro n m hnm ω ⟨s, hs, hω⟩
    exact ⟨s, Finset.image_subset_image (Finset.range_mono hnm) hs, hω⟩
  have hST (n : ℕ) : ∀ s ∈ S n, s ≤ T := by
    intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact (q j).2
  have hset : {ω | ∃ s ≤ T, (ε : ℝ) < f s ω} = ⋃ n, A n := by
    ext ω
    constructor
    · rintro ⟨s, hs, hf⟩
      have hopen : IsOpen {v : Iic T | (ε : ℝ) < f v ω} :=
        isOpen_lt continuous_const ((hc ω).comp continuous_subtype_val)
      obtain ⟨_, hj, ⟨j, rfl⟩⟩ :=
        (denseRange_denseSeq (Iic T)).inter_open_nonempty _ hopen ⟨⟨s, hs⟩, hf⟩
      exact mem_iUnion.mpr ⟨j + 1, (q j : ℝ≥0),
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩, hj⟩
    · intro hω
      obtain ⟨n, s, hs, hs'⟩ := mem_iUnion.mp hω
      exact ⟨s, hST n s hs, hs'⟩
  rw [hset, hA.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => maximal_finite_times hf hn T (S n) (hST n) ε

end MatrixChaos.Separable
