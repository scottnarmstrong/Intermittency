module

public import IntermittentField.Signed.Ninth.Defs

/-!
# The limit functional `cnlim_T` along a sequence

`sections/07-inviscid.tex:290-296`. If every `L k ω` is linear, `cnlim_T L ω` is linear (the pointwise limit
of linear maps when it exists for every test, `0` otherwise); where the pairings converge for every test,
`cnlim_T` is the limit. Also an antitone positive sequence below a given one.
-/

public section

open Filter Topology

namespace IntermittentField

variable {d : ℕ} {Ω : Type*}

/-- Where the pairings converge for every test, `cnlim_T` is their limit. -/
theorem cnlim_T_tendsto {L : ℕ → Ω → CnTest d → ℝ} {ω : Ω} (h : ∀ Ψ, ∃ l, Tendsto (fun k ↦ L k ω Ψ) atTop (𝓝 l))
    (Φ : CnTest d) : Tendsto (fun k ↦ L k ω Φ) atTop (𝓝 (cnlim_T L ω Φ)) := by
  classical
  obtain ⟨l, hl⟩ := h Φ
  have : cnlim_T L ω Φ = limUnder atTop (fun k ↦ L k ω Φ) := by
    unfold cnlim_T
    split_ifs
    rfl
  rw [this, hl.limUnder_eq]
  exact hl

/-- `cnlim_T L ω` is linear when every `L k ω` is. -/
theorem cnlim_T_isLinearMap {L : ℕ → Ω → CnTest d → ℝ} (hL : ∀ k ω, IsLinearMap ℝ (L k ω)) (ω : Ω) :
    IsLinearMap ℝ (cnlim_T L ω) := by
  classical
  by_cases h : ∀ Ψ, ∃ l, Tendsto (fun k ↦ L k ω Ψ) atTop (𝓝 l)
  · have ht := cnlim_T_tendsto h
    refine ⟨fun Φ Ψ ↦ ?_, fun c Φ ↦ ?_⟩
    · refine tendsto_nhds_unique (ht (Φ + Ψ)) ?_
      simp only [(hL _ ω).map_add]
      exact (ht Φ).add (ht Ψ)
    · refine tendsto_nhds_unique (ht (c • Φ)) ?_
      simp only [(hL _ ω).map_smul, smul_eq_mul]
      exact (ht Φ).const_mul c
  · have : cnlim_T L ω = fun _ ↦ 0 := by
      funext Φ
      unfold cnlim_T
      split_ifs
      rfl
    rw [this]
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- A positive sequence is dominated by a positive antitone sequence below `1/(k+1)`. -/
theorem cnlim_antitone_pos (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) :
    ∃ c' : ℕ → ℝ, (∀ k, 0 < c' k) ∧ (∀ k, c' k ≤ c k) ∧ Antitone c' ∧ ∀ k, c' k ≤ 1 / (k + 1) := by
  let c' : ℕ → ℝ := fun k ↦ min (1 / (k + 1)) ((Finset.range (k + 1)).inf' ⟨0, by simp⟩ c)
  have hpos : ∀ k, 0 < (Finset.range (k + 1)).inf' ⟨0, by simp⟩ c := fun k ↦
    (Finset.lt_inf'_iff _).2 fun i _ ↦ hc i
  refine ⟨c', fun k ↦ lt_min (by positivity) (hpos k), fun k ↦ (min_le_right _ _).trans
    (Finset.inf'_le _ (by simp)), fun a b hab ↦ ?_, fun k ↦ min_le_left _ _⟩
  refine min_le_min ?_ ?_
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  · exact Finset.inf'_mono _ (Finset.range_mono (by omega)) _

end IntermittentField
