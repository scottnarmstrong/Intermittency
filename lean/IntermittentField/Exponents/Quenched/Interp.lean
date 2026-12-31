module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Interpolation between orders from a dense set and power means over cells (08:284).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 1: other orders (08:284) -/
open Filter

theorem quenched_interp {a b : ℝ} {f : ℕ → ℝ → ℝ} {ξ : ℝ → ℝ} {R : Set ℝ} (hab : 0 < a)
    (hf0 : ∀ N, ∀ p ∈ Set.Icc a b, 0 ≤ f N p)
    (hpm : ∀ N, ∀ p ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, p ≤ r → f N p ≤ f N r ^ (p / r))
    (hξ : ConvexOn ℝ (Set.Icc a b) ξ) (hξ0 : ∀ p ∈ Set.Icc a b, 0 ≤ ξ p)
    (hRb : b ∈ R) (hR : R ⊆ Set.Icc a b)
    (hdense : ∀ p, a ≤ p → p < b → ∀ δ, 0 < δ → ∃ r ∈ R, p < r ∧ r < p + δ)
    (hR' : ∀ r ∈ R, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N r ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ r + ε))) :
    ∀ p ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, f N p ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ p + ε)) := by
  intro p hp ε hε
  have hb : b ∈ Set.Icc a b := hR hRb
  rcases hp.2.eq_or_lt with hpb | hpb
  · subst hpb; exact hR' _ hRb ε hε
  set K : ℝ := |ξ b - ξ p| / (b - p) with hK
  have hbp : 0 < b - p := sub_pos.2 hpb
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨r, hrR, hpr, hrδ⟩ := hdense p hp.1 hpb (ε / (2 * (K + 1))) (by positivity)
  have hr := hR hrR
  have hrb : r ≤ b := hr.2
  -- the chord
  have hchord : ξ r ≤ ξ p + (r - p) * K := by
    have ht0 : 0 ≤ (r - p) / (b - p) := div_nonneg (by linarith) hbp.le
    have ht1 : (r - p) / (b - p) ≤ 1 := (div_le_one hbp).2 (by linarith)
    have := hξ.2 hp hb (by linarith : 0 ≤ 1 - (r - p) / (b - p)) ht0 (by ring)
    have hr' : (1 - (r - p) / (b - p)) • p + ((r - p) / (b - p)) • b = r := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hr'] at this
    simp only [smul_eq_mul] at this
    refine this.trans ?_
    have : (r - p) / (b - p) * (ξ b - ξ p) ≤ (r - p) * K := by
      rw [hK, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)) hbp.le
    linarith
  have hr0 : 0 < r := by linarith [hp.1]
  have hξr := hξ0 r hr
  have hpr' : p / r ≤ 1 := (div_le_one hr0).2 hpr.le
  have hp0 : 0 ≤ p / r := div_nonneg (by linarith [hp.1]) hr0.le
  have hε2 : (r - p) * K ≤ ε / 2 := by
    have : (r - p) * (K + 1) ≤ ε / 2 := by
      calc (r - p) * (K + 1) ≤ ε / (2 * (K + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
    nlinarith
  filter_upwards [hR' r hrR (ε / 2) (by positivity), eventually_ge_atTop 0] with N hN _
  calc f N p ≤ f N r ^ (p / r) := hpm N p hp r hr hpr.le
    _ ≤ ((3 : ℝ) ^ ((N : ℝ) * (ξ r + ε / 2))) ^ (p / r) :=
        Real.rpow_le_rpow (hf0 N r hr) hN hp0
    _ = (3 : ℝ) ^ ((N : ℝ) * (ξ r + ε / 2) * (p / r)) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (3 : ℝ) ^ ((N : ℝ) * (ξ p + ε)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have : (ξ r + ε / 2) * (p / r) ≤ ξ p + ε := by
          have h1 : (ξ r + ε / 2) * (p / r) ≤ ξ r + ε / 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hpr' (by linarith : 0 ≤ ξ r + ε / 2)]
          linarith
        nlinarith

end

section
/-! ### Quenched exponents, Step 1: power means over the cells (08:284) -/
open AnomalousScaling

variable {d : ℕ}

theorem quenched_cellAvg_rpow_le {s : Set (Fin d → ℤ)} (hs : s.Finite) {x : s → ℝ} (hx : ∀ y, 0 ≤ x y)
    {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) :
    cellAvg s (fun y ↦ x y ^ p) ≤ cellAvg s (fun y ↦ x y ^ r) ^ (p / r) := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  have hr : 0 < r := hp.trans_le hpr
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rcases Nat.eq_zero_or_pos (Nat.card s) with h0 | hpos
  · have : IsEmpty s := Finite.card_eq_zero_iff.1 h0
    simp [Real.zero_rpow (div_pos hp hr).ne']
  set n : ℝ := (Nat.card s : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.2 hpos
  have hcard : ∑ _y : s, n⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← hn_def]
    field_simp
  have key := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ ↦ n⁻¹) (fun y ↦ x y ^ p)
    (fun _ _ ↦ by positivity) hcard (fun y _ ↦ Real.rpow_nonneg (hx y) _) (one_le_div hp |>.2 hpr)
  have e1 : ∑ y : s, n⁻¹ * x y ^ p = (∑ y : s, x y ^ p) / n := by
    rw [← Finset.mul_sum]; ring
  have e2 : ∑ y : s, n⁻¹ * (x y ^ p) ^ (r / p) = (∑ y : s, x y ^ r) / n := by
    rw [← Finset.mul_sum]
    simp_rw [← Real.rpow_mul (hx _), mul_div_cancel₀ _ hp.ne']
    ring
  rw [e1, e2] at key
  have h0 : 0 ≤ (∑ y : s, x y ^ p) / n :=
    div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hx y) _) hn.le
  calc (∑ y : s, x y ^ p) / n = (((∑ y : s, x y ^ p) / n) ^ (r / p)) ^ (p / r) := by
        rw [← Real.rpow_mul h0, show r / p * (p / r) = 1 by field_simp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) key (div_pos hp hr).le

end

end IntermittentField
