module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import IntermittentField.Exponents.Existence.Fekete
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The smoothed sequence of a joining inequality

`sections/12-order.tex:80-108`. For a nondecreasing sequence `s ≥ 3 / 4` which grows at most like
`ρ ^ n`, and a weight `1 / 3 ≤ r < 1` with `ρ ^ 2 r ≤ 1`, let `F(J) = ∑_{t ≥ 0} r ^ t s(J + t)`. A
joining inequality with `F` on the right side gives the limit of `n⁻¹ log F(n)`, and `n⁻¹ log s(n)`
has the same limit. The paper has the weight `r = 1 / 3`.

The paper joins blocks of nearly equal length. Here `F(J + a) ≤ r ^ (-a) F(J)` gives the joining
inequality for all lengths at least `2`, and the limit follows from the version of Fekete's lemma in
`IntermittentField.exexist_fekete`.
-/

public section

open Filter Topology

namespace QuenchedIntermittency

/-- The smoothed sequence `F(J) = ∑_{t ≥ 0} r ^ t s(J + t)`. -/
@[expose] noncomputable def orderSmooth (r : ℝ) (s : ℕ → ℝ) (J : ℕ) : ℝ := ∑' t : ℕ, r ^ t * s (J + t)

section

variable {s : ℕ → ℝ} {K ρ r : ℝ}

theorem orderSmooth_summable (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hup : ∀ n, s n ≤ K * ρ ^ n) (J : ℕ) :
    Summable fun t : ℕ ↦ r ^ t * s (J + t) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by positivity) (h₀ _)) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one (r := ρ * r) (by positivity) hρ).mul_left (K * ρ ^ J))
  refine (mul_le_mul_of_nonneg_left (hup (J + t)) (by positivity)).trans_eq ?_
  rw [pow_add, mul_pow]
  ring

theorem orderSmooth_le_pow (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hup : ∀ n, s n ≤ K * ρ ^ n) (J : ℕ) :
    orderSmooth r s J ≤ K * (1 - ρ * r)⁻¹ * ρ ^ J := by
  have hgeo := (hasSum_geometric_of_lt_one (r := ρ * r) (by positivity) hρ).mul_left (K * ρ ^ J)
  refine ((orderSmooth_summable h₀ hr₀ hρ₀ hρ hup J).tsum_le_tsum (fun t ↦ ?_) hgeo.summable).trans_eq
    (hgeo.tsum_eq.trans (by ring))
  refine (mul_le_mul_of_nonneg_left (hup (J + t)) (by positivity)).trans_eq ?_
  rw [pow_add, mul_pow]
  ring

/-- The first `a` terms and the remainder, which is the smoothed sequence at `J + a`. -/
theorem orderSmooth_split (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hup : ∀ n, s n ≤ K * ρ ^ n) (J a : ℕ) :
    orderSmooth r s J = ∑ t ∈ Finset.range a, r ^ t * s (J + t) +
      r ^ a * orderSmooth r s (J + a) := by
  unfold orderSmooth
  rw [← (orderSmooth_summable h₀ hr₀ hρ₀ hρ hup J).sum_add_tsum_nat_add a, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun t ↦ ?_
  rw [pow_add, show J + (t + a) = J + a + t by ring]
  ring

theorem orderSmooth_nonneg (hr₀ : 0 < r) (h₀ : ∀ n, 0 ≤ s n) (J : ℕ) : 0 ≤ orderSmooth r s J :=
  tsum_nonneg fun t ↦ mul_nonneg (by positivity) (h₀ _)

theorem orderSmooth_term_le (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hup : ∀ n, s n ≤ K * ρ ^ n) (J t : ℕ) : r ^ t * s (J + t) ≤ orderSmooth r s J :=
  (orderSmooth_summable h₀ hr₀ hρ₀ hρ hup J).le_tsum t fun _ _ ↦ mul_nonneg (by positivity) (h₀ _)

theorem orderSmooth_self_le (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hup : ∀ n, s n ≤ K * ρ ^ n) (J : ℕ) : s J ≤ orderSmooth r s J := by
  have := orderSmooth_split h₀ hr₀ hρ₀ hρ hup J 1
  rw [Finset.sum_range_one, pow_zero, one_mul, add_zero] at this
  rw [this]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (orderSmooth_nonneg hr₀ h₀ _))

theorem orderSmooth_add_le (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1)
    (hr₃ : 1 / 3 ≤ r) (hup : ∀ n, s n ≤ K * ρ ^ n) (J a : ℕ) :
    orderSmooth r s (J + a) ≤ 3 ^ a * orderSmooth r s J := by
  have h := orderSmooth_split h₀ hr₀ hρ₀ hρ hup J a
  have h₁ : 0 ≤ ∑ t ∈ Finset.range a, r ^ t * s (J + t) :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (h₀ _)
  have h₂ : 1 ≤ (3 : ℝ) ^ a * r ^ a := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith only [hr₃])
  rw [h, mul_add, ← mul_assoc]
  exact (le_mul_of_one_le_left (orderSmooth_nonneg hr₀ h₀ _) h₂).trans
    (le_add_of_nonneg_left (by positivity))

theorem orderSmooth_monotone (hmono : Monotone s) (h₀ : ∀ n, 0 ≤ s n) (hr₀ : 0 < r) (hρ₀ : 0 < ρ)
    (hρ : ρ * r < 1) (hup : ∀ n, s n ≤ K * ρ ^ n) : Monotone (orderSmooth r s) := fun J J' hJ ↦
  (orderSmooth_summable h₀ hr₀ hρ₀ hρ hup J).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (hmono (by omega)) (by positivity))
    (orderSmooth_summable h₀ hr₀ hρ₀ hρ hup J')

private theorem basic_bounds (hlow : ∀ n, 3 / 4 ≤ s n) (hr₃ : 1 / 3 ≤ r) (hr₁ : r < 1) (hρ₁ : 1 ≤ ρ)
    (hρ : ρ ^ 2 * r ≤ 1) (hup : ∀ n, s n ≤ K * ρ ^ n) :
    (∀ n, 0 ≤ s n) ∧ 0 < ρ ∧ 0 < r ∧ ρ * r < 1 ∧ ∀ n, 3 / 4 ≤ orderSmooth r s n := by
  have h₀ : ∀ n, 0 ≤ s n := fun n ↦ (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hlow n)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hr₀ : 0 < r := by linarith only [hr₃]
  have hρr : ρ * r < 1 := by
    by_contra h
    push Not at h
    nlinarith only [hρ, hρ₁, h, hr₁, mul_le_mul_of_nonneg_left h hρ₀.le]
  exact ⟨h₀, hρ₀, hr₀, hρr, fun n ↦ (hlow n).trans (orderSmooth_self_le h₀ hr₀ hρ₀ hρr hup n)⟩

/-- The joining inequality for the smoothed sequence, at all lengths at least `2`. -/
theorem orderSmooth_join {B : ℕ} (hlow : ∀ n, 3 / 4 ≤ s n) (hr₃ : 1 / 3 ≤ r) (hr₁ : r < 1)
    (hρ₁ : 1 ≤ ρ) (hρ : ρ ^ 2 * r ≤ 1)
    (hK : 1 ≤ K) (hup : ∀ n, s n ≤ K * ρ ^ n)
    (hjoin : ∀ a b t : ℕ, 2 ≤ a → 2 ≤ b →
      (3 : ℝ) ^ a ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) ∨ (3 : ℝ) ^ b ≤ K ∨
        s (a + b + t) ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) * s (b + t) * orderSmooth r s a + K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      orderSmooth r s (a + b) ≤ C * ((a + b : ℕ) + 3 : ℝ) ^ (B + 2) *
        orderSmooth r s a * orderSmooth r s b := by
  obtain ⟨h₀, hρ₀, hr₀, hρr, hF⟩ := basic_bounds hlow hr₃ hr₁ hρ₁ hρ hup
  have hF₀ (n : ℕ) := orderSmooth_nonneg hr₀ h₀ n
  have hr : 0 < 1 - ρ * r := sub_pos.2 hρr
  set G : ℝ := (1 - r)⁻¹ with hG
  have hG₀ : 0 < G := inv_pos.2 (sub_pos.2 hr₁)
  set K' : ℝ := K * (1 - ρ * r)⁻¹ with hK'
  have hK'₀ : 0 < K' := by positivity
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  set C : ℝ := K * 2 ^ (B + 2) * 2 + 2 * (G * K + K') with hC
  have hC₁ : K * 2 ^ (B + 2) * 2 ≤ C := le_add_of_nonneg_right (by positivity)
  have h2B : (1 : ℝ) ≤ 2 ^ (B + 2) := one_le_pow₀ (by norm_num)
  have hKC : K * 2 ≤ C := by nlinarith only [hC₁, h2B, hK₀]
  refine ⟨C, by linarith only [hK, hKC], fun a b ha hb ↦ ?_⟩
  set N : ℕ := a + b with hN
  have hX : (1 : ℝ) ≤ ((N : ℕ) + 3 : ℝ) ^ (B + 2) :=
    one_le_pow₀ (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith only [this])
  set X : ℝ := ((N : ℕ) + 3 : ℝ) ^ (B + 2) with hXdef
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hFa := hF a
  have hFb := hF b
  -- the polynomial factor at the depths `t ≤ N`
  have hpoly (t : ℕ) (ht : t ≤ N) : ((N + t : ℕ) + 3 : ℝ) ^ (B + 2) ≤ 2 ^ (B + 2) * X := by
    rw [hXdef, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (t : ℝ) ≤ N := by exact_mod_cast ht
    push_cast
    linarith only [this]
  by_cases h₁ : ∃ t ≤ N, (3 : ℝ) ^ a ≤ K * ((N + t : ℕ) + 3 : ℝ) ^ (B + 2)
  · obtain ⟨t, ht, h⟩ := h₁
    have h₂ := orderSmooth_add_le h₀ hr₀ hρ₀ hρr hr₃ hup b a
    rw [show b + a = N by omega] at h₂
    have h₃ : (3 : ℝ) ^ a ≤ K * (2 ^ (B + 2) * X) :=
      h.trans (mul_le_mul_of_nonneg_left (hpoly t ht) hK₀.le)
    have h₄ : 1 ≤ 2 * orderSmooth r s a := by linarith only [hFa]
    calc orderSmooth r s N ≤ K * (2 ^ (B + 2) * X) * orderSmooth r s b :=
          h₂.trans (mul_le_mul_of_nonneg_right h₃ (hF₀ b))
      _ ≤ K * (2 ^ (B + 2) * X) * orderSmooth r s b * (2 * orderSmooth r s a) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) (hF₀ b)) h₄
      _ = K * 2 ^ (B + 2) * 2 * (X * orderSmooth r s a * orderSmooth r s b) := by ring
      _ ≤ C * (X * orderSmooth r s a * orderSmooth r s b) := mul_le_mul_of_nonneg_right hC₁
          (mul_nonneg (mul_nonneg hX₀.le (hF₀ a)) (hF₀ b))
      _ = _ := by ring
  push Not at h₁
  by_cases h₂ : (3 : ℝ) ^ b ≤ K
  · have h₃ := orderSmooth_add_le h₀ hr₀ hρ₀ hρr hr₃ hup a b
    have h₄ : 1 ≤ 2 * orderSmooth r s b := by linarith only [hFb]
    calc orderSmooth r s N ≤ K * orderSmooth r s a :=
          h₃.trans (mul_le_mul_of_nonneg_right h₂ (hF₀ a))
      _ ≤ K * orderSmooth r s a * (X * (2 * orderSmooth r s b)) :=
          le_mul_of_one_le_right (mul_nonneg hK₀.le (hF₀ a)) (one_le_mul_of_one_le_of_one_le hX h₄)
      _ = K * 2 * (X * orderSmooth r s a * orderSmooth r s b) := by ring
      _ ≤ C * (X * orderSmooth r s a * orderSmooth r s b) := mul_le_mul_of_nonneg_right hKC
          (mul_nonneg (mul_nonneg hX₀.le (hF₀ a)) (hF₀ b))
      _ = _ := by ring
  -- all depths `t ≤ N` are joined
  have hgood (t : ℕ) (ht : t ∈ Finset.range (N + 1)) : r ^ t * s (N + t) ≤
      K * (2 ^ (B + 2) * X) * orderSmooth r s a * (r ^ t * s (b + t)) +
        K * r ^ t := by
    have htN : t ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    rcases hjoin a b t ha hb with h | h | h
    · exact absurd h (not_le.2 (h₁ t htN))
    · exact absurd h h₂
    have h₃ : s (N + t) ≤ K * (2 ^ (B + 2) * X) * s (b + t) * orderSmooth r s a + K := by
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoly t htN) hK₀.le) (h₀ _)) (hF₀ a)) le_rfl)
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
    ring
  have hsum := Finset.sum_le_sum hgood
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hgeo : ∑ t ∈ Finset.range (N + 1), r ^ t ≤ G := by
    refine ((summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum _
      fun t _ ↦ by positivity).trans_eq ?_
    rw [tsum_geometric_of_lt_one hr₀.le hr₁]
  have hFbs : ∑ t ∈ Finset.range (N + 1), r ^ t * s (b + t) ≤ orderSmooth r s b :=
    (orderSmooth_summable h₀ hr₀ hρ₀ hρr hup b).sum_le_tsum _
      fun t _ ↦ mul_nonneg (by positivity) (h₀ _)
  have hrem : r ^ (N + 1) * orderSmooth r s (N + (N + 1)) ≤ K' := by
    have h₃ := orderSmooth_le_pow h₀ hr₀ hρ₀ hρr hup (N + (N + 1))
    have h₄ : r ^ (N + 1) * ρ ^ (N + (N + 1)) ≤ 1 := by
      calc r ^ (N + 1) * ρ ^ (N + (N + 1)) ≤ r ^ (N + 1) * ρ ^ (2 * (N + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ₁ (by omega)) (by positivity)
        _ = (ρ ^ 2 * r) ^ (N + 1) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) hρ
    calc _ ≤ r ^ (N + 1) * (K' * ρ ^ (N + (N + 1))) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = K' * (r ^ (N + 1) * ρ ^ (N + (N + 1))) := by ring
      _ ≤ K' := mul_le_of_le_one_right hK'₀.le h₄
  have hsplit := orderSmooth_split h₀ hr₀ hρ₀ hρr hup N (N + 1)
  have hmain : orderSmooth r s N ≤ K * (2 ^ (B + 2) * X) * orderSmooth r s a * orderSmooth r s b +
      (G * K + K') := by
    rw [hsplit]
    have h₃ := mul_le_mul_of_nonneg_left hFbs
      (mul_nonneg (by positivity : 0 ≤ K * (2 ^ (B + 2) * X)) (hF₀ a))
    have h₄ := mul_le_mul_of_nonneg_left hgeo hK₀.le
    linarith only [hsum, h₃, h₄, hrem]
  have hunit : 1 ≤ 2 * (X * orderSmooth r s a * orderSmooth r s b) := by
    have h₃ : (3 / 4 : ℝ) * (3 / 4) ≤ orderSmooth r s a * orderSmooth r s b :=
      mul_le_mul hFa hFb (by norm_num) (hF₀ a)
    have h₄ : orderSmooth r s a * orderSmooth r s b ≤ X * (orderSmooth r s a * orderSmooth r s b) :=
      le_mul_of_one_le_left (mul_nonneg (hF₀ a) (hF₀ b)) hX
    rw [mul_assoc X]
    linarith only [h₃, h₄]
  have hU : 0 ≤ X * orderSmooth r s a * orderSmooth r s b :=
    mul_nonneg (mul_nonneg hX₀.le (hF₀ a)) (hF₀ b)
  have h₅ : 0 ≤ K * 2 ^ (B + 2) := by positivity
  have h₆ := mul_le_mul_of_nonneg_left hunit (by positivity : 0 ≤ G * K + K')
  have h₇ := mul_nonneg h₅ hU
  rw [hC]
  linarith only [hmain, h₆, h₇]

/-- The smoothing does not change the growth rate, when the rate is less than `- log r`. -/
theorem orderSmooth_removal {L : ℝ} (hmono : Monotone s) (hlow : ∀ n, 3 / 4 ≤ s n) (hr₀ : 0 < r)
    (hr₁ : r < 1) (hρ₀ : 0 < ρ) (hρ : ρ * r < 1) (hup : ∀ n, s n ≤ K * ρ ^ n) (hL₀ : 0 ≤ L)
    (hL : L < -Real.log r)
    (hF : Tendsto (fun n : ℕ ↦ Real.log (orderSmooth r s n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ Real.log (s n) / n) atTop (𝓝 L) := by
  have h₀ : ∀ n, 0 ≤ s n := fun n ↦ (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hlow n)
  have hs₀ (n : ℕ) : 0 < s n := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hlow n)
  have hle (n : ℕ) := orderSmooth_self_le h₀ hr₀ hρ₀ hρ hup n
  have hF₀ (n : ℕ) : 0 < orderSmooth r s n := (hs₀ n).trans_le (hle n)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  swap
  · filter_upwards [hF.eventually (gt_mem_nhds hc)] with n hn
    exact (div_le_div_of_nonneg_right (Real.log_le_log (hs₀ n) (hle n)) n.cast_nonneg).trans_lt hn
  set η : ℝ := L - c with hη
  have hη₀ : 0 < η := sub_pos.2 hc
  set G : ℝ := (1 - r)⁻¹ with hG
  have hG₁ : 1 ≤ G := (one_le_inv₀ (sub_pos.2 hr₁)).2 (by linarith only [hr₀])
  have hG₀ : 0 < G := zero_lt_one.trans_le hG₁
  set δ : ℝ := -Real.log r - L with hδ
  have hδ₀ : 0 < δ := sub_pos.2 hL
  obtain ⟨θ, hθ₀, hθ, hθL⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ L * θ ≤ η / 4 := by
    refine ⟨min (1 / 2) (η / (4 * (L + 1))), by positivity, min_le_left .., ?_⟩
    calc L * min (1 / 2) (η / (4 * (L + 1))) ≤ (L + 1) * (η / (4 * (L + 1))) :=
          mul_le_mul (by linarith only []) (min_le_right ..) (by positivity) (by positivity)
      _ = η / 4 := by field_simp
  set ε : ℝ := min (η / 4) (θ * δ / 4) with hε
  have hε₀ : 0 < ε := by positivity
  have hε₁ : ε ≤ η / 4 := min_le_left ..
  have hε₂ : ε ≤ θ * δ / 4 := min_le_right ..
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (Ioo_mem_nhds (sub_lt_self L hε₀)
    (lt_add_of_pos_right L hε₀)))
  have hlin (a b : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, b ≤ a * n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b / a)] with n hn
    exact (div_le_iff₀' ha).1 hn
  filter_upwards [eventually_ge_atTop (2 * n₀ + 1), hlin (θ * δ / 2) (Real.log 2 + δ) (by positivity),
    hlin (η / 4) (Real.log (2 * G)) (by positivity)] with N hN hN₁ hN₂
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set M : ℕ := ⌊θ * N⌋₊ with hM
  have hM₁ : (M : ℝ) ≤ θ * N := Nat.floor_le (by positivity)
  have hM₂ : θ * N < M + 1 := Nat.lt_floor_add_one _
  have hMN : 2 * M ≤ N := by
    have : 2 * (M : ℝ) ≤ N := by nlinarith only [hM₁, hθ, hNR]
    exact_mod_cast this
  obtain ⟨J, hJ⟩ : ∃ J, N = J + M := ⟨N - M, by omega⟩
  have hJR : (N : ℝ) = J + M := by exact_mod_cast hJ
  have hJ₀ : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have h₁ := (lt_div_iff₀ hJ₀).1 (hn₀ J (by omega)).1
  have h₂ := (div_lt_iff₀ hNR).1 (hn₀ N (by omega)).2
  -- the terms up to `M` are at most `s N`, the remainder is at most `r ^ M F(N)`
  have hmain : orderSmooth r s J ≤ G * s N + r ^ M * orderSmooth r s N := by
    rw [orderSmooth_split h₀ hr₀ hρ₀ hρ hup J M, ← hJ]
    refine add_le_add ?_ le_rfl
    calc ∑ t ∈ Finset.range M, r ^ t * s (J + t)
        ≤ ∑ t ∈ Finset.range M, r ^ t * s N := Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (hmono (by have := Finset.mem_range.1 ht; omega)) (by positivity)
      _ = (∑ t ∈ Finset.range M, r ^ t) * s N := (Finset.sum_mul ..).symm
      _ ≤ G * s N := by
          refine mul_le_mul_of_nonneg_right ?_ (h₀ N)
          refine ((summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum _
            fun t _ ↦ by positivity).trans_eq ?_
          rw [tsum_geometric_of_lt_one hr₀.le hr₁]
  have hsmall : r ^ M * orderSmooth r s N ≤ orderSmooth r s J / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (Real.log_le_log_iff (mul_pos (mul_pos (by positivity) (hF₀ N)) (by norm_num)) (hF₀ J)).1 ?_
    rw [Real.log_mul (mul_pos (by positivity) (hF₀ N)).ne' (by norm_num),
      Real.log_mul (by positivity) (hF₀ N).ne', Real.log_pow]
    have h₃ : 0 ≤ ε * (M : ℝ) := by positivity
    have h₄ : δ * (θ * N) ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left hM₂.le hδ₀.le
    have h₅ : ε * N ≤ θ * δ / 4 * N := mul_le_mul_of_nonneg_right hε₂ hNR.le
    have h₆ : δ * (M : ℝ) = -(M * Real.log r) - L * M := by rw [hδ]; ring
    have h₇ : L * (N : ℝ) = L * J + L * M := by rw [hJR]; ring
    have h₈ : ε * (N : ℝ) = ε * J + ε * M := by rw [hJR]; ring
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hN₁]
  have h3s : orderSmooth r s J ≤ 2 * G * s N := by linarith only [hmain, hsmall]
  have hlog := Real.log_le_log (hF₀ J) h3s
  rw [Real.log_mul (by positivity) (hs₀ N).ne'] at hlog
  refine (lt_div_iff₀ hNR).2 ?_
  have h₃ : L * (M : ℝ) ≤ η / 4 * N :=
    (mul_le_mul_of_nonneg_left hM₁ hL₀).trans
      ((mul_assoc L θ N).symm.le.trans (mul_le_mul_of_nonneg_right hθL hNR.le))
  have h₄ : ε * (J : ℝ) ≤ η / 4 * N :=
    mul_le_mul hε₁ (by rw [hJR]; exact le_add_of_nonneg_right M.cast_nonneg) hJ₀.le (by positivity)
  have h₅ : L * (N : ℝ) = L * J + L * M := by rw [hJR]; ring
  have h₆ : c * (N : ℝ) = L * N - η * N := by rw [hη]; ring
  have h₇ : (0 : ℝ) < η * N := by positivity
  linarith only [h₁, h₃, h₄, h₅, h₆, h₇, hlog, hN₂]

/-- The growth rate of a sequence with the joining inequality exists, and it is the growth rate of
the smoothed sequence. -/
theorem orderSmooth_exists_rate {B : ℕ} (hmono : Monotone s) (hlow : ∀ n, 3 / 4 ≤ s n)
    (hr₃ : 1 / 3 ≤ r) (hr₁ : r < 1)
    (hρ₁ : 1 ≤ ρ) (hρ : ρ ^ 2 * r ≤ 1) (hK : 1 ≤ K) (hup : ∀ n, s n ≤ K * ρ ^ n)
    (hjoin : ∀ a b t : ℕ, 2 ≤ a → 2 ≤ b →
      (3 : ℝ) ^ a ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) ∨ (3 : ℝ) ^ b ≤ K ∨
        s (a + b + t) ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (B + 2) * s (b + t) * orderSmooth r s a + K) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ Real.log ρ ∧
      Tendsto (fun n : ℕ ↦ Real.log (s n) / n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ Real.log (orderSmooth r s n) / n) atTop (𝓝 L) := by
  obtain ⟨h₀, hρ₀, hr₀, hρr, hF⟩ := basic_bounds hlow hr₃ hr₁ hρ₁ hρ hup
  have hF₀ (n : ℕ) : 0 < orderSmooth r s n := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hF n)
  obtain ⟨C, hC, hjoin⟩ := orderSmooth_join hlow hr₃ hr₁ hρ₁ hρ hK hup hjoin
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < 1 - ρ * r := sub_pos.2 hρr
  set K' : ℝ := K * (1 - ρ * r)⁻¹ with hK'
  have hK'₁ : 1 ≤ K' := one_le_mul_of_one_le_of_one_le hK
    ((one_le_inv₀ hr).2 (by have := mul_pos hρ₀ hr₀; linarith only [this]))
  have hupF (n : ℕ) : Real.log (orderSmooth r s n) ≤ Real.log K' + n * Real.log ρ := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (hF₀ n) (orderSmooth_le_pow h₀ hr₀ hρ₀ hρr hup n)
  have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ₁
  have hlogK : 0 ≤ Real.log K' := Real.log_nonneg hK'₁
  have hlow' (n : ℕ) : -Real.log (4 / 3) ≤ Real.log (orderSmooth r s n) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by simpa using hF n)
  have hlog43 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  obtain ⟨L, hL, -⟩ := IntermittentField.exexist_fekete (A := Real.log C) (B := ((B + 2 : ℕ) : ℝ))
    (C := Real.log K' + Real.log ρ + Real.log (4 / 3)) (Real.log_nonneg hC) (Nat.cast_nonneg _)
    (f := fun n ↦ Real.log (orderSmooth r s n)) (fun a b ha hb ↦ by
      have hX : (0 : ℝ) < ((a + b : ℕ) + 3 : ℝ) := by positivity
      have h := Real.log_le_log (hF₀ (a + b)) (hjoin a b ha hb)
      rw [Real.log_mul (mul_pos (mul_pos hC₀ (pow_pos hX _)) (hF₀ a)).ne' (hF₀ b).ne',
        Real.log_mul (mul_pos hC₀ (pow_pos hX _)).ne' (hF₀ a).ne',
        Real.log_mul hC₀.ne' (pow_pos hX _).ne', Real.log_pow] at h
      linarith only [h]) (fun n hn ↦ by
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h₁ := hupF n
      have h₂ := hlow' n
      have h₃ : Real.log K' ≤ Real.log K' * n := le_mul_of_one_le_right hlogK hn₁
      have h₄ : Real.log (4 / 3) ≤ Real.log (4 / 3) * n := le_mul_of_one_le_right hlog43 hn₁
      have h₅ : 0 ≤ Real.log ρ * n := by positivity
      rw [abs_le]
      constructor <;> nlinarith only [h₁, h₂, h₃, h₄, h₅, hlogK, hlog43])
  have hinv (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL₀ : 0 ≤ L := by
    refine le_of_tendsto_of_tendsto' (hinv (-Real.log (4 / 3))) hL fun n ↦ ?_
    exact div_le_div_of_nonneg_right (hlow' n) n.cast_nonneg
  have hLρ : L ≤ Real.log ρ := by
    have h := (hinv (Real.log K')).add_const (Real.log ρ)
    rw [zero_add] at h
    refine le_of_tendsto_of_tendsto hL h ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_add' _ _ _ hn₀.ne']
    exact div_le_div_of_nonneg_right (by linarith only [hupF n]) hn₀.le
  refine ⟨L, hL₀, hLρ, orderSmooth_removal hmono hlow hr₀ hr₁ hρ₀ hρr hup hL₀
    (hLρ.trans_lt ?_) hL, hL⟩
  have h := Real.log_lt_log (mul_pos hρ₀ hr₀) hρr
  rw [Real.log_mul hρ₀.ne' hr₀.ne', Real.log_one] at h
  linarith only [h]

end

end QuenchedIntermittency
