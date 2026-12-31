module

public import AnomalousScaling.Prelim.RegAB.PathGeometry
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Field.GeomSum

/-!
# Exceptional scales in the localized iteration

Marked scales are separated by a gap of at least `h`. Each marked scale can
spoil the concentricity of at most `k` consecutive rows, while a large error
costs one row in the count. See AZ sections/05-preliminaries.tex:359–362.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem reg_spaced_order_lb (S : Finset ℤ) {h : ℝ} (a : ℤ)
    (hlo : ∀ t ∈ S, a ≤ t) (hgap : ∀ s ∈ S, ∀ t ∈ S, s < t → h ≤ (t : ℝ) - s)
    (i : Fin S.card) : (a : ℝ) + h * (i : ℕ) ≤ S.orderEmbOfFin rfl i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    have h := hlo _ (S.orderEmbOfFin_mem rfl ⟨0, hi⟩)
    simpa only [Nat.cast_zero, mul_zero, add_zero] using (Int.cast_le.2 h : (a : ℝ) ≤ _)
  | succ i ih =>
    have hi' : i < S.card := by omega
    have hm₁ := S.orderEmbOfFin_mem rfl ⟨i, hi'⟩
    have hm₂ := S.orderEmbOfFin_mem rfl ⟨i + 1, hi⟩
    have hlt : S.orderEmbOfFin rfl ⟨i, hi'⟩ < S.orderEmbOfFin rfl ⟨i + 1, hi⟩ :=
      (S.orderEmbOfFin rfl).strictMono (by exact Nat.lt_succ_self _)
    have hh := hgap _ hm₁ _ hm₂ hlt
    have ih' := ih hi'
    change (a : ℝ) + h * ((i + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_succ, mul_add, mul_one]
    linarith only [ih', hh]

private theorem reg_card_spaced_le (S : Finset ℤ) {h : ℝ} (hh : 0 < h)
    {a b : ℤ} (hab : a ≤ b) (hsub : S ⊆ Finset.Icc a b)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, s < t → h ≤ (t : ℝ) - s) :
    (S.card : ℝ) ≤ ((b : ℝ) - a) / h + 1 := by
  by_cases hn : S.Nonempty
  · have hc := Finset.card_pos.2 hn
    let i : Fin S.card := ⟨S.card - 1, by omega⟩
    have hlo := reg_spaced_order_lb S a (fun t ht ↦ (Finset.mem_Icc.1 (hsub ht)).1) hgap i
    have hhi : (S.orderEmbOfFin rfl i : ℝ) ≤ b := by
      exact_mod_cast (Finset.mem_Icc.1 (hsub (S.orderEmbOfFin_mem rfl i))).2
    have hi : ((i : ℕ) : ℝ) = S.card - 1 := by
      change ((S.card - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    rw [hi] at hlo
    have hh' : (S.card : ℝ) - 1 ≤ ((b : ℝ) - a) / h :=
      (le_div_iff₀ hh).2 (by linarith only [hlo, hhi])
    linarith only [hh']
  · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
    simp only [hs, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.2 (by exact_mod_cast hab)) hh.le) zero_le_one

open Classical in
/-- The nonconcentric rows are covered by intervals of length `k` starting two
scales above each relevant marked scale. -/
theorem card_regularity_pathCentre_ne_le (T : Finset ℤ) (x : Vec d) {l₀ l₁ : ℤ}
    (hl : l₀ ≤ l₁) (k : ℕ) (hk : 0 < k) {h : ℝ} (hh : 0 < h)
    (hgap : ∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) :
    (((Finset.Icc l₀ l₁).filter (fun j ↦ pathCentre T (j - (k : ℤ)) x ≠
      pathCentre T j x)).card : ℝ) ≤
      k * ((((l₁ : ℝ) - l₀) + k - 1) / h + 1) := by
  let S := T ∩ Finset.Icc (l₀ - k - 1) (l₁ - 2)
  let F (t : ℤ) := Finset.Icc (t + 2) (t + k + 1)
  have hcov : (Finset.Icc l₀ l₁).filter (fun j ↦ pathCentre T (j - (k : ℤ)) x ≠ pathCentre T j x)
      ⊆ S.biUnion F := by
    intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_filter.1 hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hj
    by_contra hnot
    refine hne (pathCentre_eq_of_noMarkedBetween T x (by omega) fun t ht htj ↦ ?_)
    by_contra h
    exact hnot (Finset.mem_biUnion.2 ⟨t, Finset.mem_inter.2 ⟨ht, Finset.mem_Icc.2
      ⟨by omega, by omega⟩⟩, Finset.mem_Icc.2 ⟨htj, by omega⟩⟩)
  have hcard : ∀ t : ℤ, (F t).card = k := by
    intro t
    change (Finset.Icc (t + 2) (t + k + 1)).card = k
    rw [Int.card_Icc]
    omega
  have hhcard : ((S.biUnion F).card : ℝ) ≤ k * S.card := by
    have h := Finset.card_biUnion_le (s := S) (t := F)
    simp only [hcard, Finset.sum_const, nsmul_eq_mul] at h
    rw [mul_comm]
    exact_mod_cast h
  have hS := reg_card_spaced_le S hh (show l₀ - k - 1 ≤ l₁ - 2 by omega)
    (fun _ ht ↦ (Finset.mem_inter.1 ht).2)
    (fun s hs t ht ↦ hgap s (Finset.mem_inter.1 hs).1 t (Finset.mem_inter.1 ht).1)
  push_cast at hS
  have hS' : (S.card : ℝ) ≤ ((l₁ : ℝ) - l₀ + k - 1) / h + 1 := by
    convert hS using 2
    ring
  exact ((by exact_mod_cast Finset.card_le_card hcov : _ ≤ ((S.biUnion F).card : ℝ)).trans hhcard).trans
    (mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg _))

/-- The good-error thresholds of AZ (05:317). -/
@[expose] noncomputable def regularityThreshold (T : Finset ℤ) (l₁ : ℤ)
    (h ε₀ : ℝ) (j : ℤ) : ℝ :=
  ε₀ * (1 + ∑ t ∈ T.filter (fun t : ℤ ↦ (j : ℝ) + h ≤ (t : ℝ) ∧ t ≤ l₁),
    (3 : ℝ) ^ (-(((t : ℝ) - j) / 8)))

/-- The marked-scale correction to the threshold is at most one half. -/
theorem regularityThreshold_le (T : Finset ℤ) (l₁ j : ℤ) {h ε₀ : ℝ}
    (hh : 8 ≤ h) (hε₀ : 0 ≤ ε₀)
    (hgap : ∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) :
    regularityThreshold T l₁ h ε₀ j ≤ 3 / 2 * ε₀ := by
  let S := T.filter (fun t : ℤ ↦ (j : ℝ) + h ≤ (t : ℝ) ∧ t ≤ l₁)
  let f (t : ℤ) := (3 : ℝ) ^ (-(((t : ℝ) - j) / 8))
  have hs : ∑ t ∈ S, f t ≤ 1 / 2 := by
    calc
      _ = ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i) := by
        have hs := Finset.sum_map (Finset.univ : Finset (Fin S.card))
          (S.orderEmbOfFin rfl).toEmbedding f
        rw [Finset.map_orderEmbOfFin_univ] at hs
        exact hs
      _ ≤ ∑ i : Fin S.card, (1 / 3 : ℝ) ^ ((i : ℕ) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmin (t : ℤ) (ht : t ∈ S) : j + 8 ≤ t := by
          have ht' := (Finset.mem_filter.1 ht).2.1
          have hreal : (j : ℝ) + (8 : ℝ) ≤ t := by linarith only [ht', hh]
          exact_mod_cast hreal
        have hi := reg_spaced_order_lb S (j + 8) hmin
          (fun s hs t ht ↦ hgap s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1) i
        have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((i : ℕ) : ℝ) by positivity)
        have hbase : (3 : ℝ) ^ (-(((i : ℕ) : ℝ) + 1)) = (1 / 3 : ℝ) ^ ((i : ℕ) + 1) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Nat.cast_succ, Real.rpow_natCast,
            one_div, inv_pow]
        rw [← hbase]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast at hi
        linarith only [hi, hprod]
      _ ≤ _ := by
        rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1))]
        simp only [pow_succ, ← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
        have hn : 0 ≤ (1 / 3 : ℝ) ^ S.card := by positivity
        have he (v : ℝ) : (v - 1) / (1 / 3 - 1) * (1 / 3) = (1 - v) / 2 := by ring
        rw [he]
        linarith only [hn]
  change ε₀ * (1 + ∑ t ∈ S, f t) ≤ _
  exact (mul_le_mul_of_nonneg_left (show 1 + ∑ t ∈ S, f t ≤ 3 / 2 by linarith only [hs]) hε₀).trans_eq
    (mul_comm _ _)

end AnomalousScaling.Prelim
