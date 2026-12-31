module

public import ScalarMultifractal.One.Pair.Light
import IntermittentField.Inviscid.Balance.Rigid.Avg
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The density drops (Section 14.2, Step 8)

Source: `sections/14b-one.tex:558`. For one realization, the points whose chain has more than a quarter of light
cells in more than `α T / 14` of `T` super-blocks have at most the proportion `e^{-2T}` of the mass. The source iterates
a conditional exponential moment; here the light cells of a given finite set `K` of scales have the mass at most
`A^{-#K}`, with `A = 2^32`, and the sets `K` are counted. -/

public section

open MeasureTheory Set Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

open Pair

variable {d : ℕ} {τ : Measure (Vec d)}

/-- The light cells of scale `m` in a union `G` of cells of scale `n` have at most the proportion `1 / A` of the mass
of `G`. -/
private theorem mul_measure_inter_light_le (A : ℝ≥0∞) {n m : ℤ} (hmn : m ≤ n) {G : Set (Vec d)}
    (hGm : MeasurableSet G) (hG : ∀ x y, cellOf n x = cellOf n y → x ∈ G → y ∈ G) :
    A * τ (G ∩ {x | IsLight A τ n m x}) ≤ τ G := by
  rw [measure_eq_tsum_halfCell n (hGm.inter (measurableSet_isLight A τ n m)), measure_eq_tsum_halfCell n hGm,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z ↦ ?_
  rw [inter_right_comm]
  rcases (G ∩ halfCell n z).eq_empty_or_nonempty with he | ⟨x, hxG, hxz⟩
  · rw [he, empty_inter, measure_empty, mul_zero]
  have hsub : halfCell n z ⊆ G := fun y hy ↦ hG x y ((show _ = z from hxz).trans (show _ = z from hy).symm) hxG
  rw [inter_eq_self_of_subset_right hsub]
  exact mul_measure_light_le A τ hmn z

/-- **Light cells at the scales of a set `K`.** -/
theorem pow_card_mul_measure_light_le (A : ℝ≥0∞) {a b : ℕ → ℤ} (hba : ∀ j, b j ≤ a j) (hab : ∀ j, a (j + 1) ≤ b j)
    {s : ℤ} (hs : a 0 ≤ s) (z : Fin d → ℤ) (K : Finset ℕ) :
    A ^ K.card * τ (halfCell s z ∩ {x | ∀ j ∈ K, IsLight A τ (a j) (b j) x}) ≤ τ (halfCell s z) := by
  have hanti : Antitone a := antitone_nat_of_succ_le fun j ↦ (hab j).trans (hba j)
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert m K hm ih =>
    have hKm (K : Finset ℕ) : MeasurableSet (halfCell s z ∩ {x | ∀ j ∈ K, IsLight A τ (a j) (b j) x}) := by
      refine (measurableSet_halfCell s z).inter ?_
      simp only [Set.ofPred_forall]
      exact Finset.measurableSet_biInter K fun j _ ↦ measurableSet_isLight A τ _ _
    have h := mul_measure_inter_light_le (τ := τ) A (hba m) (hKm K) fun x y hxy hx ↦ by
      have hc {n : ℤ} (hn : a m ≤ n) : cellOf n y = cellOf n x := ivbal_cellOf_mono hn hxy.symm
      refine ⟨(hc ((hanti (Nat.zero_le m)).trans hs)).trans hx.1, fun j hj ↦ ?_⟩
      have hjm : a m ≤ b j := (hanti (hm j hj)).trans (hab j)
      have h1 := hx.2 j hj
      rw [IsLight, hc hjm, hc (hjm.trans (hba j))]
      exact h1
    rw [Finset.card_insert_of_notMem fun h ↦ (hm m h).ne rfl, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_right ?_ _) ih
    refine le_trans (mul_le_mul_right (measure_mono fun x hx ↦ ?_) _) h
    exact ⟨⟨hx.1, fun j hj ↦ hx.2 j (Finset.mem_insert_of_mem hj)⟩, hx.2 m (Finset.mem_insert_self _ _)⟩

open Classical in
/-- **The density drops.** -/
theorem measure_density_le {a b : ℕ → ℤ} (hba : ∀ j, b j ≤ a j) (hab : ∀ j, a (j + 1) ≤ b j)
    {s : ℤ} (hs : a 0 ≤ s) (z : Fin d → ℤ) (B : ℕ → Finset ℕ) {k : ℕ} (hk : ∀ t, (B t).card = k)
    (hB : ∀ t t', t ≠ t' → Disjoint (B t) (B t')) {α : ℝ} (hα : 8 ≤ α * k) (T : ℕ) :
    τ (halfCell s z ∩ {x | α * T / 14 < ({t ∈ Finset.range T |
        (k : ℝ) / 4 < {j ∈ B t | IsLight (2 ^ 32) τ (a j) (b j) x}.card} : Finset ℕ).card}) ≤
      ENNReal.ofReal (Real.exp (-(2 * T))) * τ (halfCell s z) := by
  let 𝒮 := {S ∈ (Finset.range T).powerset | α * T / 14 < (S.card : ℝ)}
  let 𝒦 (S : Finset ℕ) := {K ∈ (S.biUnion B).powerset | k * S.card ≤ 4 * K.card}
  let L (K : Finset ℕ) := halfCell s z ∩ {x | ∀ j ∈ K, IsLight (2 ^ 32) τ (a j) (b j) x}
  have hsub : halfCell s z ∩ {x | α * T / 14 < ({t ∈ Finset.range T |
        (k : ℝ) / 4 < {j ∈ B t | IsLight (2 ^ 32) τ (a j) (b j) x}.card} : Finset ℕ).card} ⊆
      ⋃ S ∈ 𝒮, ⋃ K ∈ 𝒦 S, L K := by
    rintro x ⟨hxs, hx⟩
    let S := {t ∈ Finset.range T | (k : ℝ) / 4 < {j ∈ B t | IsLight (2 ^ 32) τ (a j) (b j) x}.card}
    have hd : ((S : Set ℕ)).PairwiseDisjoint fun t ↦ {j ∈ B t | IsLight (2 ^ 32) τ (a j) (b j) x} :=
      fun t _ t' _ h ↦ (hB t t' h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    let K := S.biUnion fun t ↦ {j ∈ B t | IsLight (2 ^ 32) τ (a j) (b j) x}
    refine mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hx⟩,
      mem_iUnion₂.2 ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.biUnion_mono fun t _ ↦ Finset.filter_subset _ _), ?_⟩, hxs, fun j hj ↦ ?_⟩⟩
    · rw [Finset.card_biUnion hd, Finset.mul_sum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have := (Finset.mem_filter.1 ht).2
      have h4 := (div_lt_iff₀' (four_pos (α := ℝ))).1 this
      exact_mod_cast h4.le
    · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hj
      exact (Finset.mem_filter.1 ht).2
  -- one set `K`
  have hL (S K) (hK : K ∈ 𝒦 S) : τ (L K) ≤ (2 ^ (8 * (k * S.card)))⁻¹ * τ (halfCell s z) := by
    have h1 := pow_card_mul_measure_light_le (τ := τ) (2 ^ 32) hba hab hs z K
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), mul_comm]
    refine le_trans (mul_le_mul_left ?_ _) h1
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by have := (Finset.mem_filter.1 hK).2; lia)
  have hS (S) (hS : S ∈ 𝒮) : τ (⋃ K ∈ 𝒦 S, L K) ≤ (2 ^ (4 * T))⁻¹ * τ (halfCell s z) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hL S)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hc : (𝒦 S).card ≤ 2 ^ (k * S.card) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset]
      refine Nat.pow_le_pow_right two_pos ((Finset.card_biUnion_le).trans ?_)
      simp [hk, mul_comm]
    have h7 : 4 * T ≤ 7 * (k * S.card) := by
      have h1 := (Finset.mem_filter.1 hS).2
      have h2 : (8 : ℝ) * T ≤ α * k * T := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) k)
      have h4 : (4 * T : ℝ) ≤ 7 * (k * S.card) := by linarith
      exact_mod_cast h4
    calc ((𝒦 S).card : ℝ≥0∞) * (2 ^ (8 * (k * S.card)))⁻¹
      _ ≤ 2 ^ (k * S.card) * (2 ^ (8 * (k * S.card)))⁻¹ := mul_le_mul_left (by exact_mod_cast hc) _
      _ = (2 ^ (7 * (k * S.card)))⁻¹ := by
        rw [show 8 * (k * S.card) = k * S.card + 7 * (k * S.card) by ring, pow_add,
          ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
      _ ≤ _ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h7)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hS).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hc : 𝒮.card ≤ 2 ^ T := (Finset.card_filter_le _ _).trans (by rw [Finset.card_powerset, Finset.card_range])
  calc (𝒮.card : ℝ≥0∞) * (2 ^ (4 * T))⁻¹ ≤ 2 ^ T * (2 ^ (4 * T))⁻¹ := mul_le_mul_left (by exact_mod_cast hc) _
    _ = (2 ^ (3 * T))⁻¹ := by
      rw [show 4 * T = T + 3 * T by ring, pow_add, ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    _ ≤ _ := by
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      refine ENNReal.inv_le_inv.2 ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 2 * (T : ℝ) = T * 2 by ring, Real.exp_nat_mul, pow_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

end ScalarMultifractal.One.Diff.Limit
