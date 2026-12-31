module

public import IntermittentField.Corollaries.Separations.Pair
import IntermittentField.Genealogy.Split.Main.Scales

/-! # The pair scales of all the pairs `x_i, x_j` (Corollary 3.11)

For every pair `i, j`, the height at the pair scale tends to `λ_{ij}` (`06-genealogy.tex:148`): to
`λ♭` if `i = j`, and to `min_{i ≤ l < j} θ_l` otherwise, for the vectors `G` whose nonzero-sum
conditions hold.
-/

public section

open Filter Topology Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

/-- On `[i, j)`, `i < j`, the infimum of `θ` is attained. -/
theorem crsepn_min (θ : Fin (r - 1) → ℝ) {i j : Fin r} (hij : i < j) :
    ∃ l₀ : Fin (r - 1), (i : ℕ) ≤ l₀ ∧ (l₀ : ℕ) < j ∧
      θ l₀ = (⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l) ∧
      ∀ l : Fin (r - 1), (i : ℕ) ≤ l → (l : ℕ) < j → θ l₀ ≤ θ l := by
  have hi : (i : ℕ) < r - 1 := by have := j.2; have : (i : ℕ) < j := hij; omega
  have hne : Nonempty {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j} :=
    ⟨⟨⟨i, hi⟩, by have : (i : ℕ) < j := hij; simp [min_eq_left this.le, max_eq_right this.le, this]⟩⟩
  obtain ⟨⟨l₀, h1, h2⟩, h3⟩ := exists_eq_ciInf_of_finite (f := fun l :
    {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j} ↦ θ l)
  have hij' : (i : ℕ) < j := hij
  rw [min_eq_left hij'.le] at h1
  rw [max_eq_right hij'.le] at h2
  refine ⟨l₀, h1, h2, h3, fun l hl1 hl2 ↦ ?_⟩
  rw [h3]
  exact ciInf_le (Set.finite_range _).bddBelow
    (⟨l, by simp [min_eq_left hij'.le, max_eq_right hij'.le, hl1, hl2]⟩ :
      {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j})

/-- The height at the pair scale of `x_i, x_j` tends to `λ_{ij}`. -/
theorem crsepn_hpair (hr : 2 ≤ r) {cstar : ℝ} (hc : 0 < cstar) {ν γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {m n : ℕ → ℤ} {s : ℕ → Fin (r - 1) → ℤ}
    (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2) {lamb : ℝ} {θ : Fin (r - 1) → ℝ}
    (hθ : ∀ l, 0 < θ l ∧ θ l < lamb)
    (hlimb : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lamb))
    (hlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l') (lam₂ : Fin r → Fin r → ℝ)
    (hlam : ∀ i, lam₂ i i = lamb)
    (hlam₂ : ∀ i j : Fin r, i ≠ j → lam₂ i j =
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l)
    (G : Fin (r - 1) → Vec d)
    (hG : ∀ i j : Fin r, i < j → (∑ l : Fin (r - 1),
      if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = lam₂ i j then G l else 0) ≠ 0) (i j : Fin r) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N))) atTop
      (𝓝 (lam₂ i j)) := by
  have _ := hθ -- not needed here (`n_N < s_N l` is assumed); kept for the caller's signature
  have key : ∀ i j : Fin r, i < j → Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N))) atTop
      (𝓝 (lam₂ i j)) := fun i j hij ↦ by
    obtain ⟨l₀, h1, h2, h3, h4⟩ := crsepn_min θ hij
    rw [hlam₂ i j hij.ne, ← h3]
    refine crsepn_pair_height hc hγ hγ0 hs hlim hsθ G hij h4 ?_
    have := hG i j hij
    rwa [hlam₂ i j hij.ne, ← h3] at this
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · subst h
    rw [hlam]
    have : ∀ N, pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G i) (n N) (n N) = n N :=
      fun N ↦ gnsplit_pairScale_self _ _ ((hs N ⟨0, by omega⟩).1.le.trans
        (hs N ⟨0, by omega⟩).2.le)
    simpa only [this] using hlimb
  · have hsym : lam₂ i j = lam₂ j i := by
      rw [hlam₂ i j h.ne', hlam₂ j i h.ne, min_comm, max_comm]
    rw [hsym]
    simpa only [gnsplit_pairScale_comm] using key j i h

end

end IntermittentField
