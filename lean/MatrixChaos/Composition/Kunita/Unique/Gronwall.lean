module

public import MatrixChaos.Composition.Kunita.Sum.Grid
public import MatrixChaos.Common.Gronwall.Grid

/-! # A Gronwall lemma along dyadic grids

A function `h` bounded by `L` on `[s, Λ]` that is at every `u ∈ [s, Λ]` below `K` times the left
Riemann sums of `h` on the dyadic grids of `[s, u]` vanishes (`sections/07-pf-composition.tex:3`,
Gronwall's lemma in the form needed after the discrete localisation): the dyadic case of
`gridGronwall`.
-/

public section

open Finset Set
open scoped NNReal

namespace MatrixChaos

variable {s Λ : ℝ≥0}

/-- **Gronwall along dyadic grids.** -/
theorem kunita_gronwall {K L : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ L) {h : ℝ≥0 → ℝ}
    (hL : ∀ u ∈ Icc s Λ, h u ≤ L)
    (hstep : ∀ u ∈ Icc s Λ, ∀ b : ℝ, (∀ n : ℕ, K * ∑ j ∈ range (2 ^ n),
      (((u - s : ℝ≥0) : ℝ) / 2 ^ n) * h (kunitaGrid s u (2 ^ n) j) ≤ b) → h u ≤ b) :
    ∀ u ∈ Icc s Λ, h u ≤ 0 :=
  gridGronwall hK hL0 hL fun u hu ε hε => by
    by_contra hcon
    have e : (((u - s : ℝ≥0) : ℝ)) = u - s := NNReal.coe_sub hu.1
    have := hstep u hu (h u - ε) fun n => by
      by_contra hn
      refine hcon ⟨2 ^ n, by positivity, kunitaGrid s u (2 ^ n), fun j _ => ⟨le_kunitaGrid j, ?_⟩, ?_⟩
      · simp [kunitaGrid, e, mul_div_assoc]
      · simp only [e, ← mul_sum] at hn
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        linarith
    linarith
end MatrixChaos
