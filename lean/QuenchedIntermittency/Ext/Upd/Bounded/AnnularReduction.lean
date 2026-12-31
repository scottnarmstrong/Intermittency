module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Reduction of the scale coefficients to annular errors

The deterministic step (e.b.sumeps) of `sections/10-bounded.tex:129-134`. The capped double sum is
bounded by one series in the annuli, with weight one at the `N` interior annuli and geometric
weights `q^{k-N}`, `q = 3^{-1/128}`, at the boundary annuli. -/

public section

open scoped ENNReal

namespace QuenchedIntermittency

private theorem min_tsum_le (c : ℝ≥0∞) (x : ℕ → ℝ≥0∞) : min c (∑' i, x i) ≤ ∑' i, min c (x i) := by
  by_cases h : ∃ i, c ≤ x i
  · obtain ⟨i, hi⟩ := h
    calc
      _ ≤ min c (x i) := (min_le_left _ _).trans (min_eq_left hi).symm.le
      _ ≤ _ := ENNReal.le_tsum (f := fun i ↦ min c (x i)) i
  · push Not at h
    exact (min_le_right _ _).trans_eq (tsum_congr fun i ↦ (min_eq_right (h i).le).symm)

/-- The capped linear term is at most the geometric mean of the cap and the linear term. -/
private theorem capped_term_le {S C b v : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hv : 0 ≤ v) :
    min S (C * (b ^ 2 * v)) ≤ b * (max C (Real.sqrt (S * C)) * min v (Real.sqrt v)) := by
  have hx : 0 ≤ C * (b ^ 2 * v) := by positivity
  have h₁ : min S (C * (b ^ 2 * v)) ≤ b * (max C (Real.sqrt (S * C)) * v) := by
    refine (min_le_right _ _).trans ?_
    calc
      _ = b * (C * (b * v)) := by ring
      _ ≤ b * (max C (Real.sqrt (S * C)) * (1 * v)) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by rw [one_mul]
  have h₂ : min S (C * (b ^ 2 * v)) ≤ b * (max C (Real.sqrt (S * C)) * Real.sqrt v) := by
    calc
      _ ≤ Real.sqrt (S * (C * (b ^ 2 * v))) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hS hx) hS
      _ = b * (Real.sqrt (S * C) * Real.sqrt v) := by
        rw [show S * (C * (b ^ 2 * v)) = b ^ 2 * (S * C * v) by ring, Real.sqrt_mul (sq_nonneg b),
          Real.sqrt_sq hb, Real.sqrt_mul (by positivity)]
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _
  rcases min_cases v (Real.sqrt v) with h | h <;> rw [h.1] <;> assumption

/-- The weights `q^{k-l}` of the `N` scales `l < N` sum to at most `q^{k-N} / (1-q)`. -/
private theorem scale_weights_le (Q : ℝ≥0∞) (N k : ℕ) :
    ∑ l ∈ Finset.range N, (if l ≤ k then Q ^ (k - l) else 0) ≤ Q ^ (k - N) * (1 - Q)⁻¹ := by
  let e (l : ℕ) := k - l - (k - N)
  have he : Set.InjOn e ({l ∈ Finset.range N | l ≤ k} : Finset ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only [e] at hab
    omega
  rw [← Finset.sum_filter]
  calc
    _ = ∑ l ∈ Finset.range N with l ≤ k, Q ^ (k - N) * Q ^ e l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have := Finset.mem_range.1 (Finset.mem_filter.1 hl).1
      rw [← pow_add]
      congr 1
      simp only [e]
      omega
    _ = Q ^ (k - N) * ∑ i ∈ ({l ∈ Finset.range N | l ≤ k}).image e, Q ^ i := by
      rw [← Finset.mul_sum, Finset.sum_image he]
    _ ≤ _ := by
      rw [← ENNReal.tsum_geometric]
      gcongr
      exact ENNReal.sum_le_tsum _

/-- Exchange of the sums over the scales and the annuli. -/
private theorem scale_annulus_exchange (Q : ℝ≥0∞) (N : ℕ) (H : ℕ → ℝ≥0∞) :
    ∑ l ∈ Finset.range N, ∑' i, Q ^ i * H (l + i) ≤ ∑' k, Q ^ (k - N) * (1 - Q)⁻¹ * H k := by
  calc
    _ ≤ ∑ l ∈ Finset.range N, ∑' k, (if l ≤ k then Q ^ (k - l) else 0) * H k := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      refine le_trans (le_of_eq (tsum_congr fun i ↦ ?_)) (ENNReal.tsum_comp_le_tsum_of_injective
        (add_right_injective l) fun k ↦ (if l ≤ k then Q ^ (k - l) else 0) * H k)
      simp
    _ = ∑' k, (∑ l ∈ Finset.range N, if l ≤ k then Q ^ (k - l) else 0) * H k := by
      simp_rw [Finset.sum_mul]
      exact (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun k ↦ by gcongr; exact scale_weights_le Q N k

/-- **(e.b.sumeps)**. If each `ε_j`, `a ≤ j ≤ b`, has the capped annular bound (e.b.eps) with finite
annular errors `w`, then `∑ ε_j` is at most `N B` plus the weighted series of the majorants
`min w √w` over the annuli `b, b-1, …`, where `N = b + 1 - a`. -/
theorem sum_coefficients_le_annular_series {S C B q : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hq : 0 < q) (hq₁ : q < 1) {a b : ℤ} {N : ℕ} (hN : (N : ℤ) = b + 1 - a) {ε : ℤ → ℝ}
    (hε₀ : ∀ j, 0 ≤ ε j) {w : ℤ → ℝ≥0∞} (hw : ∀ i, w i ≠ ∞)
    (hε : ∀ j ∈ Finset.Icc a b, ENNReal.ofReal (ε j) ≤ min (ENNReal.ofReal S)
      (ENNReal.ofReal B + ENNReal.ofReal C * ∑' i : ℕ, ENNReal.ofReal ((q ^ 2) ^ i) * w (j - i))) :
    ENNReal.ofReal (∑ j ∈ Finset.Icc a b, ε j) ≤ ENNReal.ofReal (N * B) +
      ∑' k : ℕ, ENNReal.ofReal (q ^ (k - N) * (max C (Real.sqrt (S * C)) / (1 - q) *
        min (w (b - k)).toReal (Real.sqrt (w (b - k)).toReal))) := by
  let G := max C (Real.sqrt (S * C))
  have hG : 0 ≤ G := hC.trans (le_max_left _ _)
  let g (i : ℤ) : ℝ := G * min (w i).toReal (Real.sqrt (w i).toReal)
  have hg (i : ℤ) : 0 ≤ g i := mul_nonneg hG (le_min ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
  let Q := ENNReal.ofReal q
  have hQ : (1 - Q)⁻¹ = ENNReal.ofReal (1 - q)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ hq.le, ENNReal.ofReal_one]
  have hterm (j : ℤ) (hj : j ∈ Finset.Icc a b) :
      ENNReal.ofReal (ε j) ≤ ENNReal.ofReal B + ∑' i : ℕ, Q ^ i * ENNReal.ofReal (g (j - i)) := by
    refine (hε j hj).trans ?_
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ENNReal.ofReal B + min (ENNReal.ofReal S) (∑' i : ℕ, ENNReal.ofReal C *
          (ENNReal.ofReal ((q ^ 2) ^ i) * w (j - i))) := by
        rcases le_total (ENNReal.ofReal S) (∑' i : ℕ, ENNReal.ofReal C *
          (ENNReal.ofReal ((q ^ 2) ^ i) * w (j - i))) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans le_add_self
        · rw [min_eq_right h]; exact min_le_right _ _
      _ ≤ _ := by
        gcongr
        refine (min_tsum_le _ _).trans (ENNReal.tsum_le_tsum fun i ↦ ?_)
        rw [← ENNReal.ofReal_toReal (hw (j - i)), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_min, ← ENNReal.ofReal_pow hq.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_right_comm q 2 i]
        exact capped_term_le hS hC (by positivity) (pow_le_one₀ hq.le hq₁.le) ENNReal.toReal_nonneg
  have hIcc : Finset.Icc a b = (Finset.range N).image fun l : ℕ ↦ b - l := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ ⟨(b - j).toNat, by omega, by omega⟩, by rintro ⟨l, hl, rfl⟩; omega⟩
  have hinj : Set.InjOn (fun l : ℕ ↦ b - (l : ℤ)) (Finset.range N) := fun x _ y _ h ↦ by
    simp only at h; omega
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hε₀ j]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.sum_const, hIcc, Finset.card_image_of_injOn hinj, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  · rw [hIcc, Finset.sum_image hinj]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ ↦ tsum_congr fun i ↦ ?_))
      ((scale_annulus_exchange Q N fun k ↦ ENNReal.ofReal (g (b - k))).trans
        (le_of_eq (tsum_congr fun k ↦ ?_)))
    · rw [Nat.cast_add, sub_add_eq_sub_sub]
    · rw [hQ, ← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (inv_nonneg.2 (by linarith)))]
      congr 1
      simp only [g, G]
      ring

end QuenchedIntermittency
