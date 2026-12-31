module

public import MatrixChaos.Common.Gronwall.Grid

/-! # A Gronwall lemma along uniform grids

If `F ≥ 0` is bounded on `[0, T]` and, for each `t ≤ T` and `ε > 0`, some uniform grid of `[0, t]`
gives `F t ≤ c · (t / N) ∑_{j<N} F (j t / N) + ε`, then `F = 0` on `[0, T]`: the case `s = 0` of
`gridGronwall`.
-/

public section
open Finset
open scoped NNReal

namespace MatrixChaos

/-- Discrete Gronwall along uniform grids (no regularity of `F`). -/
theorem itoUnique_gronwall {F : ℝ≥0 → ℝ} {T : ℝ≥0} {K c : ℝ} (hc : 0 ≤ c)
    (hF0 : ∀ t ≤ T, 0 ≤ F t) (hFK : ∀ t ≤ T, F t ≤ K)
    (h : ∀ t ≤ T, ∀ ε > 0, ∃ N : ℕ, 0 < N ∧
      F t ≤ c * ((t : ℝ) / N * ∑ j ∈ range N, F (j * t / N)) + ε) :
    ∀ t ≤ T, F t = 0 := fun t ht =>
  le_antisymm (gridGronwall (s := 0) (Λ := T) hc ((hF0 0 zero_le).trans (hFK 0 zero_le)) 
    (fun u hu => hFK u hu.2) (fun u hu ε hε => by
      obtain ⟨N, hN, hF⟩ := h u hu.2 ε hε
      refine ⟨N, hN, fun j => j * u / N, fun j _ => ⟨zero_le, ?_⟩, by simpa using hF⟩
      simp [mul_div_assoc]) t ⟨zero_le, ht⟩) (hF0 t ht)
end MatrixChaos
