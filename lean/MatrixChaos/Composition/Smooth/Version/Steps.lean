module

public import MatrixChaos.Composition.Smooth.Moments.Order
public import MatrixChaos.Composition.Smooth.Moments.Bounds
public import MatrixChaos.Composition.Forward.Partition

/-! # Time increments of `D^iφ^π` between two nested partitions

For a partition `π` of `[0, t]` and a partition `ρ` of `[t, t']`, the composition along `π ++ ρ.tail` is the
composition along `π` followed by the one along `ρ`, and the `L^q` distance of their `i`-th derivatives
is at most `C (t' - t)^{q/2}`, uniformly in the multipliers, the partitions and the point
(`flowMoment_jet_increment_of_top` along `τ_k = (π ++ ρ.tail)_k`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem map_range_getD {l : List ℝ≥0} (hl : l ≠ []) :
    (List.range (l.length - 1 + 1)).map (fun j => l.getD j 0) = l := by
  refine List.ext_getElem (by simp [Nat.sub_add_cancel (List.length_pos_iff.2 hl)]) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂,
    Option.getD_some]

/-- Two consecutive partitions as one sequence of times, with the intermediate time at step `N0`. -/
theorem exists_steps_append {t t' : ℝ≥0} {π ρ : List ℝ≥0} (hπ : IsFlowPartition 0 t π)
    (hρ : IsFlowPartition t t' ρ) (ht' : t' ≤ Λ) :
    ∃ (N N0 : ℕ) (τ : ℕ → ℝ≥0), N0 ≤ N ∧ (∀ j < N, 0 ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ) ∧
      τ N = t' ∧ τ N0 = t ∧ (List.range (N + 1)).map τ = π ++ ρ.tail ∧
      (List.range (N0 + 1)).map τ = π := by
  have hν := hπ.split_append hρ
  have hπ0 : π ≠ [] := by
    rintro rfl
    cases hπ.1
  have hν0 : π ++ ρ.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hπ0 _
  let τ : ℕ → ℝ≥0 := fun j => (π ++ ρ.tail).getD j 0
  have hN : (List.range ((π ++ ρ.tail).length - 1 + 1)).map τ = π ++ ρ.tail := map_range_getD hν0
  have hN0 : (List.range (π.length - 1 + 1)).map τ = π := by
    conv_rhs => rw [← map_range_getD hπ0]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    have hpl := List.length_pos_iff.2 hπ0
    have hlt : j < π.length := by omega
    simp only [τ, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hlt]
  have hlast (n : ℕ) : ((List.range (n + 1)).map τ).getLast? = some (τ n) := by
    rw [List.getLast?_map, List.getLast?_range]
    rfl
  refine ⟨(π ++ ρ.tail).length - 1, π.length - 1, τ, ?_, fun j hj => ?_, ?_, ?_, hN, hN0⟩
  · have : π.length ≤ (π ++ ρ.tail).length := by simp
    have := List.length_pos_iff.2 hπ0
    omega
  · have h0 : j < (π ++ ρ.tail).length := by omega
    have h1 : j + 1 < (π ++ ρ.tail).length := by omega
    simp only [τ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
      Option.getD_some]
    exact ⟨zero_le, List.pairwise_iff_getElem.1 hν.2.2 j (j + 1) h0 h1 (Nat.lt_succ_self j),
      ((hν.mem_Icc (List.getElem_mem h1)).2).trans ht'⟩
  · have := hlast ((π ++ ρ.tail).length - 1)
    rw [hN, hν.2.1] at this
    exact (Option.some.inj this).symm
  · have := hlast (π.length - 1)
    rw [hN0, hπ.2.1] at this
    exact (Option.some.inj this).symm

/-- **Time increments of the `i`-th derivative between nested partitions**, `1 ≤ i ≤ k + 1`. -/
theorem IsFlowDriverK.exists_lintegral_iteratedFDeriv_split_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 0 Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', 0 ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ (t t' : ℝ≥0) (π ρ : List ℝ≥0), IsFlowPartition 0 t π → IsFlowPartition t t' ρ → t' ≤ Λ →
      ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ENNReal.ofReal (‖iteratedFDeriv ℝ i (flowEuler V b (π ++ ρ.tail) ω) x -
        iteratedFDeriv ℝ i (flowEuler V b π ω) x‖ ^ q) ∂P ≤
          ENNReal.ofReal (C * ((t' - t : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) := by
  have hiq : 2 ≤ i * q := by nlinarith
  have hlow := fun m (hm : m ∈ Icc 1 (k + 1)) => h.exists_moment_iteratedFDeriv_steps B m
    (mem_Icc.1 hm).1 (mem_Icc.1 hm).2 hiq
  have htop := h.exists_moment_iteratedFDeriv_steps B i hi1 hik hq
  choose! Cf hCf0 hCf using hlow
  obtain ⟨Ct, hCt0, hCt⟩ := htop
  set C' : ℝ := ∑ m ∈ Icc 1 (k + 1), Cf m + Ct with hC'
  have hC'0 : 0 ≤ C' := add_nonneg (sum_nonneg fun m hm => hCf0 m hm) hCt0
  obtain ⟨C, hC0, hC⟩ := flowMoment_jet_increment_of_top h B hi1 hik hq C'
    (fun m h1 h2 b hb N τ hτ x => ⟨(hCf m (mem_Icc.2 ⟨h1, by omega⟩) b hb N τ hτ x).1,
      (hCf m (mem_Icc.2 ⟨h1, by omega⟩) b hb N τ hτ x).2.trans
        ((single_le_sum (f := Cf) (fun j hj => hCf0 j hj) (mem_Icc.2 ⟨h1, by omega⟩)).trans
          (le_add_of_nonneg_right hCt0))⟩)
  refine ⟨C, hC0, fun b hb t t' π ρ hπ hρ ht' x => ?_⟩
  obtain ⟨N, N0, τ, hN0, hτ, hτN, hτN0, hν, hπ'⟩ := exists_steps_append hπ hρ ht'
  have hb' : ∀ a a', 0 ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B := hb
  obtain ⟨hi, hle⟩ := hC b hb' N τ hτ N0 hN0 x
    ⟨(hCt b hb' N0 τ (fun l hl => hτ l (by omega)) x).1,
      (hCt b hb' N0 τ (fun l hl => hτ l (by omega)) x).2.trans
        (le_add_of_nonneg_left (sum_nonneg fun m hm => hCf0 m hm))⟩
  have htt' : t ≤ t' := by
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hρ.2.1
    exact (hρ.mem_Icc (by rw [hl]; simp)).1
  rw [hν, hπ'] at hi
  rw [hν, hπ', hτN, hτN0, ← NNReal.coe_sub htt'] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

end MatrixChaos
