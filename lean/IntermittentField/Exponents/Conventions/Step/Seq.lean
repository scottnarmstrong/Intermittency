module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Short increments of a monotone sequence with a block recurrence (08:37-39)

If `u` is nondecreasing and `u(g + h) ≤ 3^{ξ h} u(g)` for `g ≥ K`, then `u(g + t) ≤ C 3^{ξ t} u(g)` for all
`g`, `t`: from `g ≥ K` in steps of `h` (`⌊t/h⌋ + 1` of them, then monotonicity); from `g < K`, by
`u(g + t) ≤ u(K + t)` and `u(K) ≤ B ≤ (B/lo) u(g)`.
-/

public section

namespace IntermittentField

theorem exconv_short_seq (u : ℕ → ℝ) (hmono : Monotone u) {h K : ℕ} (hh : 0 < h) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hstep : ∀ g, K ≤ g → u (g + h) ≤ (3 : ℝ) ^ (ξ * h) * u g) {B lo : ℝ} (hlo : 0 < lo)
    (hlow : ∀ g, lo ≤ u g) (hB : u K ≤ B) (g t : ℕ) :
    u (g + t) ≤ (3 : ℝ) ^ (ξ * h) * max 1 (B / lo) * (3 : ℝ) ^ (ξ * t) * u g := by
  have hu0 : ∀ g, 0 ≤ u g := fun g ↦ hlo.le.trans (hlow g)
  -- iterate the step
  have hiter : ∀ k g, K ≤ g → u (g + k * h) ≤ ((3 : ℝ) ^ (ξ * h)) ^ k * u g := by
    intro k
    induction k with
    | zero => intro g _; simp
    | succ k ih =>
      intro g hg
      have h1 := hstep (g + k * h) (by omega)
      have h2 := ih g hg
      calc u (g + (k + 1) * h) = u (g + k * h + h) := by ring_nf
        _ ≤ _ := h1
        _ ≤ (3 : ℝ) ^ (ξ * h) * (((3 : ℝ) ^ (ξ * h)) ^ k * u g) := by gcongr
        _ = _ := by ring
  -- from `g ≥ K`
  have hcase1 : ∀ g, K ≤ g → u (g + t) ≤ (3 : ℝ) ^ (ξ * h) * (3 : ℝ) ^ (ξ * t) * u g := by
    intro g hg
    set k := t / h + 1 with hk
    have hkh1 : t ≤ k * h := by
      have := Nat.lt_div_mul_add (a := t) hh
      rw [hk]; nlinarith [Nat.div_add_mod t h, Nat.mod_lt t hh]
    have hkh2 : k * h ≤ t + h := by
      rw [hk, add_mul, one_mul]
      have := Nat.div_mul_le_self t h
      omega
    have h1 := hmono (show g + t ≤ g + k * h by omega)
    refine h1.trans ((hiter k g hg).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hu0 g)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (k * h : ℝ) ≤ t + h := by exact_mod_cast hkh2
    nlinarith
  by_cases hgK : K ≤ g
  · refine (hcase1 g hgK).trans ?_
    have h1 : (3 : ℝ) ^ (ξ * h) * (3 : ℝ) ^ (ξ * t) ≤
        (3 : ℝ) ^ (ξ * h) * max 1 (B / lo) * (3 : ℝ) ^ (ξ * t) := by
      calc (3 : ℝ) ^ (ξ * h) * (3 : ℝ) ^ (ξ * t) = (3 : ℝ) ^ (ξ * h) * 1 * (3 : ℝ) ^ (ξ * t) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_right h1 (hu0 g)
  · have hgK' : g ≤ K := by omega
    have h1 := hmono (show g + t ≤ K + t by omega)
    refine h1.trans ((hcase1 K le_rfl).trans ?_)
    have h2 : u K ≤ max 1 (B / lo) * u g := by
      refine hB.trans ?_
      calc B = B / lo * lo := by field_simp
        _ ≤ max 1 (B / lo) * lo := by gcongr; exact le_max_right _ _
        _ ≤ max 1 (B / lo) * u g := mul_le_mul_of_nonneg_left (hlow g) (le_trans zero_le_one (le_max_left _ _))
    calc (3 : ℝ) ^ (ξ * h) * (3 : ℝ) ^ (ξ * t) * u K
        ≤ (3 : ℝ) ^ (ξ * h) * (3 : ℝ) ^ (ξ * t) * (max 1 (B / lo) * u g) := by
          gcongr
      _ = _ := by ring

end IntermittentField
