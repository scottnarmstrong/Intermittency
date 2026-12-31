module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Ext.IncRate.RateTail
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absorption of the boundary-layer series at a small fractional depth. -/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

private theorem inc_eventually_growing_ratio {A B a b : ℝ} (_hA : 0 < A) (hB : 0 < B) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, A * (3 : ℝ) ^ (a * ((n : ℝ) + 2)) ≤
      B * (3 : ℝ) ^ (b * ((n : ℝ) + 2)) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
    (ht.const_mul_atTop (sub_pos.2 h))
  have he := (tendsto_atTop.1 ht' (A / B))
  filter_upwards [he] with n hn
  change A / B ≤ (3 : ℝ) ^ ((b - a) * ((n : ℝ) + 2)) at hn
  have hh := (div_le_iff₀ hB).1 hn
  calc
    _ ≤ ((3 : ℝ) ^ ((b - a) * ((n : ℝ) + 2)) * B) * (3 : ℝ) ^ (a * ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      rw [mul_comm _ B, mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2
      ring

private theorem inc_choose_layer_rates {p ξ ε : ℝ} (hp : 2 ≤ p) (hξ : 0 < ξ) (hξp : ξ < p / 2)
    (hε : 0 < ε) :
    ∃ θ α β : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < α ∧ α < ξ ∧ ξ < β ∧ β < p ∧
      ξ - ε < α * (1 - θ) ∧ β - θ * (p - 1) < α * (1 - θ) := by
  have hgap : 0 < p - 1 - ξ := by linarith
  let θ := min (1 / 4) (ε / (4 * ξ))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1 / 4 := min_le_left _ _
  have hθ₂ : θ * ξ ≤ ε / 4 := by
    have := (le_div_iff₀ (show 0 < 4 * ξ by positivity)).1 (min_le_right (1 / 4 : ℝ) (ε / (4 * ξ)))
    change θ * (4 * ξ) ≤ ε at this
    linarith
  let δ := min (ξ / 2) (min (ε / 8) (θ * (p - 1 - ξ) / 8))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδξ : δ ≤ ξ / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδθ : δ ≤ θ * (p - 1 - ξ) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδp : δ ≤ (p - 1 - ξ) / 8 := hδθ.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hgap.le (by linarith)) (by norm_num))
  refine ⟨θ, ξ - δ, ξ + δ, hθ, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · nlinarith only [hθ₂, hδε, hε, mul_nonneg hθ.le hδ.le]
  · nlinarith only [hδθ, hθ, hgap, mul_pos hθ hgap, mul_nonneg hθ.le hδ.le]

/-- At the scale indexed by N+2, a lower bound at fractional depth beats the fine-cell error
whenever the structure exponent is strictly below p/2. This gives a bound uniform in every
parameter for which the same projected-moment inequality holds. -/
theorem inc_lower_rate_of_series {ι : ℕ → Type*} (S : ℕ → ℝ≥0∞) (X : (n : ℕ) → ι n → ℝ≥0∞)
    {p ξ c C : ℝ} (hp : 2 ≤ p) (hξ : 0 < ξ) (hξp : ξ < p / 2) (hc : 0 < c) (hC : 0 < C)
    (hS : ∀ n, 0 < S n ∧ S n < ⊤)
    (hlim : Tendsto (fun n : ℕ ↦ Real.logb 3 (S n).toReal / ((n : ℝ) + 2)) atTop (𝓝 ξ))
    (J H : ℤ)
    (hX : ∀ (n : ℕ) (k : ℤ), 4 ≤ (n : ℤ) + 2 → 3 ≤ k → J ≤ (n : ℤ) + 3 - k →
      ∀ i : ι n,
        ENNReal.ofReal c * S ((n : ℤ) + 1 - k - H).toNat ^ (1 / p : ℝ) ≤
          X n i + ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
            ∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ))) * S (n + s) ^ (1 / p : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι n,
      ENNReal.ofReal ((3 : ℝ) ^ ((ξ - ε) / p * ((n : ℝ) + 2))) ≤ X n i := by
  have hp0 : 0 < p := by linarith
  obtain ⟨θ, α, β, hθ, hθ₁, hα, hαξ, hξβ, hβ, htarget, hgap⟩ := inc_choose_layer_rates hp hξ hξp hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (incrate_exponent_tail S hp0 hαξ hξβ hβ hS hlim)
  let a := (β - θ * (p - 1)) / p
  let b := α * (1 - θ) / p
  let A := C * (3 : ℝ) ^ (2 * (1 - 1 / p)) * (1 - (3 : ℝ) ^ (β / p - 1))⁻¹
  let B := c * (3 : ℝ) ^ (α / p * (1 - (H : ℝ)))
  have hA : 0 < A := by
    have hq : (3 : ℝ) ^ (β / p - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 ((div_lt_one hp0).2 hβ))
    dsimp [A]
    positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hhalf : 0 < B / 2 := by positivity
  let nR (n : ℕ) : ℝ := n + 2
  have hnR : Tendsto nR atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlarge₁ : ∀ᶠ n : ℕ in atTop, 4 ≤ θ * nR n :=
    (hnR.const_mul_atTop hθ).eventually_ge_atTop 4
  have hlarge₂ : ∀ᶠ n : ℕ in atTop, max ((J : ℝ) - 1) ((n₀ : ℝ) + H + 1) ≤ (1 - θ) * nR n :=
    (hnR.const_mul_atTop (sub_pos.2 hθ₁)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (max 2 n₀), hlarge₁, hlarge₂,
    inc_eventually_growing_ratio hA hhalf (div_lt_div_of_pos_right hgap hp0),
    inc_eventually_growing_ratio one_pos hhalf (div_lt_div_of_pos_right htarget hp0)] with n hn hk₁ hk₂ hsmall hh i
  let k := ⌊θ * nR n⌋
  have hklo : θ * nR n - 1 ≤ (k : ℝ) := (Int.sub_one_lt_floor _).le
  have hkhi : (k : ℝ) ≤ θ * nR n := Int.floor_le _
  have hk : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ (k : ℝ) by linarith)
  have hj : J ≤ (n : ℤ) + 3 - k := by
    have := le_trans (le_max_left _ _) hk₂
    exact_mod_cast (show (J : ℝ) ≤ (n : ℝ) + 3 - (k : ℝ) by dsimp [nR] at *; linarith)
  have hbase : (n₀ : ℤ) ≤ (n : ℤ) + 1 - k - H := by
    have := le_trans (le_max_right _ _) hk₂
    exact_mod_cast (show (n₀ : ℝ) ≤ (n : ℝ) + 1 - (k : ℝ) - (H : ℝ) by dsimp [nR] at *; linarith)
  let m := ((n : ℤ) + 1 - k - H).toNat
  have hm : n₀ ≤ m := by omega
  have hmR : (m : ℝ) + 2 = nR n + 1 - (k : ℝ) - (H : ℝ) := by
    dsimp [m, nR]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hlead : ENNReal.ofReal (B * (3 : ℝ) ^ (b * nR n)) ≤
      ENNReal.ofReal c * S m ^ (1 / p : ℝ) := by
    refine le_trans ?_ (mul_le_mul_right (hn₀ m hm).1 _)
    dsimp only [B]
    rw [← ENNReal.ofReal_mul hc.le, mul_assoc, ← Real.rpow_add (by norm_num)]
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc.le)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hmR]
    calc
      _ = α / p * (nR n + 1 - (k : ℝ) - (H : ℝ)) + α / p * ((k : ℝ) - θ * nR n) := by
        dsimp only [b]
        ring
      _ ≤ _ := add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.le hp0.le) (sub_nonpos.2 hkhi))
  have htail : ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
        (∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ))) * S (n + s) ^ (1 / p : ℝ)) ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (a * nR n)) := by
    refine (mul_le_mul_right (hn₀ n ((le_max_right _ _).trans hn)).2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let Q := (1 - (3 : ℝ) ^ (β / p - 1))⁻¹
    have hq : (3 : ℝ) ^ (β / p - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 ((div_lt_one hp0).2 hβ))
    have hQ : 0 ≤ Q := inv_nonneg.mpr (sub_nonneg.mpr hq.le)
    have hq' : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).2 (by linarith))
    have hexp : -((k : ℝ) - 1) * (1 - 1 / p) + β / p * nR n ≤
        2 * (1 - 1 / p) + a * nR n := by
      calc
        _ ≤ -(θ * nR n - 2) * (1 - 1 / p) + β / p * nR n := by
          apply add_le_add _ le_rfl
          apply mul_le_mul_of_nonneg_right _ hq'
          linarith only [hklo]
        _ = _ := by
          dsimp only [a]
          field_simp
          ring
    change (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
      ((3 : ℝ) ^ (β / p * nR n) * Q) ≤ A * (3 : ℝ) ^ (a * nR n)
    calc
      _ = (C * Q) * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p) + β / p * nR n) := by
        rw [Real.rpow_add (by norm_num)]
        ac_rfl
      _ ≤ (C * Q) * (3 : ℝ) ^ (2 * (1 - 1 / p) + a * nR n) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
      _ = _ := by
        rw [Real.rpow_add (by norm_num)]
        dsimp only [A, Q]
        ac_rfl
  have hmain := hlead.trans (hX n k (by omega) hk hj i)
  have hsmall' := htail.trans (ENNReal.ofReal_le_ofReal hsmall)
  have hb : (0 : ℝ) ≤ B / 2 * (3 : ℝ) ^ (b * nR n) := by positivity
  have hsplit : ENNReal.ofReal (B * (3 : ℝ) ^ (b * nR n)) =
      ENNReal.ofReal (B / 2 * (3 : ℝ) ^ (b * nR n)) + ENNReal.ofReal (B / 2 * (3 : ℝ) ^ (b * nR n)) := by
    rw [← ENNReal.ofReal_add hb hb]
    congr 1
    ring
  have habs : ENNReal.ofReal (B / 2 * (3 : ℝ) ^ (b * nR n)) ≤ X n i := by
    apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
    rw [← hsplit]
    exact hmain.trans (add_le_add_right hsmall' _)
  exact (ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hh)).trans habs

end IntermittentField
