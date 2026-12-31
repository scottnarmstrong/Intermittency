module

public import ScalarMultifractal.WeightedRecursion.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The choice of the parameters (P1)-(P7) (Section 5.2)

Source: `sections/05-dimension.tex:95-105`, with the conditions "for `γ ≤ γ₁`" of Lemma 5.4
(`:192`) and of the proof of Lemma 5.6 (`:228-262`). The parameters are fixed in the order of the
source: `Λ`, `b`, `ε₂`, then `γ₁`; the constants which enter only the choice of `γ₁` are quantified
after `ε₂`, so they may depend on `q`, `ε`, `Λ`, `b`, `ε₂`. Every condition on `γ` holds for all
small `γ > 0`, because the block depth `M = ⌊Λ/(γ log 3)⌋` tends to infinity as `γ ↓ 0`. -/

public section

open Filter Topology

namespace ScalarMultifractal.WeightedRecursion

/-- The block depth `M = ⌊Λ/(γ log 3)⌋` tends to infinity as `γ ↓ 0`. -/
private theorem tendsto_depth {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun γ : ℝ ↦ ⌊Λ / (γ * Real.log 3)⌋₊) (𝓝[>] 0) atTop := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine tendsto_nat_floor_atTop.comp ((tendsto_inv_nhdsGT_zero.const_mul_atTop
    (div_pos hΛ h3)).congr fun γ ↦ ?_)
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv (Λ / Real.log 3)]

private theorem tendsto_three_pow_depth {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun γ : ℝ ↦ ((3 : ℝ) ^ ⌊Λ / (γ * Real.log 3)⌋₊)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_depth hΛ))

/-- If `X ≤ r/2` and `K ≥ 1`, then `X^K ≤ r^K/2`. -/
private theorem pow_le_half_mul_pow {X r : ℝ} (hX : 0 ≤ X) (h : X ≤ 1 / 2 * r) {K : ℕ} (hK : 1 ≤ K) :
    X ^ K ≤ 1 / 2 * r ^ K := by
  have hr : 0 ≤ r := by linarith only [hX, h]
  refine (pow_le_pow_left₀ hX h K).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num) (by lia))
    (pow_nonneg hr K)

private theorem exp_mul_natCast (a : ℝ) (K : ℕ) : Real.exp (a * K) = Real.exp a ^ K := by
  rw [mul_comm, Real.exp_nat_mul]

private theorem exp_neg_mul_natCast (a : ℝ) (K : ℕ) : Real.exp (-a) ^ K = Real.exp (-(a * K)) := by
  rw [← exp_mul_natCast, neg_mul]

/-- The bottom tests: `2^K p_test^{δ_b (K-2)/4} ≤ e^{-2ΛK}/2` for `K ≥ 10` (the source, `:262`). -/
theorem two_pow_mul_testProbability_le {ε Λ : ℝ} (hε : 0 < ε) (hΛ : 0 ≤ Λ) {K : ℕ} (hK : 10 ≤ K) :
    2 ^ K * testProbability ε Λ ^ (ε / 10 * ((K : ℝ) - 2) / 4) ≤
      1 / 2 * Real.exp (-(2 * Λ * K)) := by
  have hK' : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.2 hK
  have h1 : testProbability ε Λ ^ (ε / 10 * ((K : ℝ) - 2) / 4) ≤ Real.exp (-(8 * (Λ + 1)) * K) := by
    rw [testProbability, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have e : -(40 * (Λ + 1) / (ε / 10)) * (ε / 10 * ((K : ℝ) - 2) / 4) =
        -(10 * (Λ + 1)) * (K - 2) := by
      field_simp
      ring
    rw [e]
    nlinarith only [hK', hΛ]
  have h2 : 2 * Real.exp (-(8 * (Λ + 1))) ≤ 1 / 2 * Real.exp (-(2 * Λ)) := by
    have h3 : Real.exp (-(8 * (Λ + 1))) ≤ Real.exp (-2) * Real.exp (-(2 * Λ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hΛ])
    have h4 : Real.exp (-2) ≤ 1 / 4 := by
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h6 : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]
        nlinarith only [h5]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h6
    have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(2 * Λ))).le
    linarith only [h3, h7]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [exp_mul_natCast, ← mul_pow, ← exp_neg_mul_natCast (2 * Λ)]
  exact pow_le_half_mul_pow (by positivity) h2 (by lia)

/-- **The parameters (P1)-(P4).** For an order `q ∈ (0, 1)`, `ε > 0` and the constants `k_*`, `ε_*`,
`C'`, `C_ch` and `C_cmp` of Lemma 5.3, in the order of the source: `Λ` with (P2), the least `b` with
(P3), and `ε₂` with (P4). -/
theorem exists_parameters {d : ℕ} (k : ℕ) {εs : ℝ} (C' Cch Ccmp : ℝ) (hεs : 0 < εs) {q ε : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤ ε / 10 * decayExponent d Λ q ∧
    ∃ b : ℕ, k + 4 ≤ b ∧
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-decayExponent d Λ q) ∧
      (∀ b' : ℕ, k + 4 ≤ b' → b' < b →
        Real.exp (-decayExponent d Λ q) < (3 : ℝ) ^ (-((b' : ℝ) * q / 2))) ∧
    ∃ ε₂ ∈ Set.Ioc 0 εs, 2 * C' * Cch * b * ε₂ ≤ 1 ∧
      ε₂ ^ (2 * q) ≤ Real.exp (-decayExponent d Λ q) := by
  classical
  obtain ⟨hq0, hq1⟩ := hq
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  -- (P2)
  have hP2 : Tendsto (fun Λ : ℝ ↦ ε / 10 * decayExponent d Λ q) atTop atTop := by
    have hc : 0 < ε / 10 * (2 / ((d : ℝ) + 2) * q * (1 - q)) := by positivity
    refine (tendsto_id.const_mul_atTop hc).congr fun Λ ↦ ?_
    rw [decayExponent, id]
    ring
  obtain ⟨Λ, hΛ, hΛ1⟩ := ((hP2.eventually_ge_atTop
    (Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))))).and (eventually_ge_atTop 1)).exists
  refine ⟨Λ, hΛ1, hΛ, ?_⟩
  have hE := Real.exp_pos (-decayExponent d Λ q)
  generalize Real.exp (-decayExponent d Λ q) = E at *
  -- (P3)
  have hP3 : Tendsto (fun b : ℕ ↦ (3 : ℝ) ^ (-((b : ℝ) * q / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℕ ↦ (b : ℝ) * q / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hq0).atTop_div_const two_pos
    exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp h1)
  have hb : ∃ b : ℕ, k + 4 ≤ b ∧ (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ E :=
    ((eventually_ge_atTop (k + 4)).and (hP3.eventually_le_const hE)).exists
  refine ⟨Nat.find hb, (Nat.find_spec hb).1, (Nat.find_spec hb).2, fun b' hb' hlt ↦ ?_, ?_⟩
  · exact not_le.1 fun h ↦ Nat.find_min hb hlt ⟨hb', h⟩
  -- (P4)
  generalize Nat.find hb = b
  have h0 : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun e : ℝ ↦ 2 * C' * Cch * b * e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (2 * C' * Cch * b)
  have h2 : Tendsto (fun e : ℝ ↦ e ^ (2 * q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : 2 * q ≠ 0)] using
      h0.rpow_const (p := 2 * q) (.inr (by positivity))
  have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioc 0 εs := Ioc_mem_nhdsGT hεs
  obtain ⟨e, he, he1, he2⟩ :=
    (h3.and ((h1.eventually_le_const one_pos).and (h2.eventually_le_const hE))).exists
  exact ⟨e, he, he1, he2⟩

/-- `γ M log 3 ≤ Λ` for `M = ⌊Λ/(γ log 3)⌋`. -/
private theorem mul_depth_le {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    γ * ⌊Λ / (γ * Real.log 3)⌋₊ * Real.log 3 ≤ Λ := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ (mul_pos hγ h3)).1 (Nat.floor_le (div_nonneg hΛ (mul_pos hγ h3).le))
  linarith only [h]

/-- The second condition of Lemma 5.4. -/
private theorem eventually_mul_rpow_le (A : ℝ) {p E : ℝ} (hp : 0 < p) (hE : 0 < E) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), A * γ ^ p ≤ E := by
  have h0 : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (h0.rpow_const (p := p) (.inr hp.le)).const_mul A
  rw [Real.zero_rpow hp.ne', mul_zero] at h
  exact h.eventually_le_const hE

/-- Condition (i) of Lemma 5.6: the positions of the cells in the outer layers. -/
private theorem eventually_interior {Λ δ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ K : ℕ, 1 ≤ K →
      2 ^ K * (a * ((3 : ℝ) ^ ⌊Λ / (γ * Real.log 3)⌋₊)⁻¹) ^ (δ * K / 5) ≤
        1 / 2 * Real.exp (-(2 * Λ * K)) := by
  have h := (((tendsto_three_pow_depth hΛ).const_mul a).rpow_const (p := δ / 5)
    (.inr (by positivity))).const_mul 2
  rw [mul_zero, Real.zero_rpow (by positivity), mul_zero] at h
  filter_upwards [h.eventually_le_const
    (by positivity : 0 < 1 / 2 * Real.exp (-(2 * Λ)))] with γ hγ K hK
  rw [show δ * K / 5 = δ / 5 * K by ring, Real.rpow_mul_natCast (by positivity), ← mul_pow,
    ← exp_neg_mul_natCast (2 * Λ)]
  exact pow_le_half_mul_pow (by positivity) hγ hK

/-- Condition (ii) of Lemma 5.6: the count of the bad scales. -/
private theorem eventually_count {Λ θ Ccnt B : ℝ} (hθ : 0 < θ) (hC : 0 < Ccnt)
    (hB : 1 ≤ B) (b : ℕ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ K : ℕ, 1 ≤ K →
      2 * B * Real.exp (-(θ * (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ)) / (Ccnt * γ))) ≤
        1 / 2 * Real.exp (-(2 * Λ * K)) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have h : Tendsto (fun γ : ℝ ↦ Real.exp (-(θ / Ccnt * γ⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hθ hC))
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const
    (by positivity : 0 < (4 * B)⁻¹ * Real.exp (-(2 * Λ)))] with γ hγ0 hγ K hK
  have hγ0 : 0 < γ := hγ0
  have h1 : Real.exp (-(θ * (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ)) / (Ccnt * γ))) ≤
      Real.exp (-(θ / Ccnt * γ⁻¹)) ^ K := by
    rw [exp_neg_mul_natCast]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e : θ * (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ)) / (Ccnt * γ) =
        θ / Ccnt * γ⁻¹ * K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ) := by
      field_simp
    rw [e]
    refine le_mul_of_one_le_right ?_ (Nat.one_le_cast.2 (by lia))
    exact mul_nonneg (mul_nonneg (div_pos hθ hC).le (inv_nonneg.2 hγ0.le)) K.cast_nonneg
  have h2 : Real.exp (-(θ / Ccnt * γ⁻¹)) ^ K ≤ (4 * B)⁻¹ * Real.exp (-(2 * Λ)) ^ K := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le hγ K).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (inv_nonneg.2 (by linarith only [hB]))
      (inv_le_one_of_one_le₀ (by linarith only [hB])) (by lia)) (pow_nonneg (Real.exp_pos _).le K)
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq ?_
  rw [exp_neg_mul_natCast]
  field_simp
  norm_num

/-- Condition (iii) of Lemma 5.6: the sizes of the shells above the cells. -/
private theorem eventually_shells {Λ a : ℝ} (ha : 0 < a) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ K : ℕ, 1 ≤ K →
      2 ^ K * Real.exp (-(a * γ ^ (-(3 / 4) : ℝ) * K)) ≤ 1 / 2 * Real.exp (-(2 * Λ * K)) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(3 / 4) : ℝ) < 0)).const_mul_atTop ha)).const_mul 2
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const
    (by positivity : 0 < 1 / 2 * Real.exp (-(2 * Λ)))] with γ hγ K hK
  rw [← exp_neg_mul_natCast, ← exp_neg_mul_natCast (2 * Λ), ← mul_pow]
  exact pow_le_half_mul_pow (mul_nonneg zero_le_two (Real.exp_pos _).le) hγ hK

/-- Condition (iv) of Lemma 5.6: a bound `A e^{-a (M - s)}` is small for small `γ`. -/
private theorem eventually_exp_depth {Λ a E : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (hE : 0 < E) (A s : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      A * Real.exp (-(a * ((⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) - s))) ≤ E := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ (-s)
    (tendsto_natCast_atTop_atTop.comp (tendsto_depth hΛ))).const_mul_atTop ha)).const_mul A
  rw [mul_zero] at h
  exact h.eventually_le_const hE

/-- **The threshold `γ₁` of (P7).** Let `Λ ≥ 1` and `b` be fixed. For every threshold `γ' > 0` (which
collects `γ_B`, `γ₀` of Lemma 5.3, the one of Lemma 5.5 and those of the cited lemmas) and all
constants `C_α`, `C_cnt > 0`, `c > 0`, `C_reg`, `C₄` and `j_d` there is `γ₁ ≤ min(γ', 1/256)` with
`C_α √γ₁ ≤ 1/8` such that for `γ ≤ γ₁` and `M = ⌊Λ/(γ log 3)⌋` the following hold: `γ M log 3 ≤ Λ` of
(P6); the two conditions of Lemma 5.4; and in the proof of Lemma 5.6, for every `K ≥ 1`, the bounds
for (i), for (ii) with the threshold `ϑ = δ_b/(40(b + 10))` of the count of bad scales, for (iii),
and for (iv) `M ≥ j_d + 10`, the failure of the test (d), and the error of the resampling. -/
theorem exists_gamma_threshold {d : ℕ} (hd : 1 ≤ d) {q ε Λ : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hΛ : 1 ≤ Λ) (b : ℕ) {γ' Ccnt c : ℝ} (hγ' : 0 < γ') (Cα : ℝ) (hCcnt : 0 < Ccnt) (hc : 0 < c)
    (Creg C₄ : ℝ) (jd : ℕ) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ γ' ∧ γ₁ ≤ 1 / 256 ∧ Cα * √γ₁ ≤ 1 / 8 ∧
    ∀ γ ∈ Set.Ioc 0 γ₁,
    let M : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
    γ * M * Real.log 3 ≤ Λ ∧
    (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4) ≤ Real.exp (-decayExponent d Λ q) ∧
    b + 2 ≤ M ∧
    (∀ K : ℕ, 1 ≤ K → 2 ^ K * (2 * d * ((3 : ℝ) ^ M)⁻¹) ^ (ε / 10 * K / 5) ≤
      1 / 2 * Real.exp (-(2 * Λ * K))) ∧
    Ccnt * γ ≤ ε / 10 / (40 * (b + 10)) ∧
    (∀ K : ℕ, 1 ≤ K → 2 * ((b : ℝ) + 10) *
        Real.exp (-(ε / 10 / (40 * (b + 10)) * (K * (M + b + 2 : ℕ)) / (Ccnt * γ))) ≤
      1 / 2 * Real.exp (-(2 * Λ * K))) ∧
    (∀ K : ℕ, 1 ≤ K → 2 ^ K *
        Real.exp (-(c * (ε / 10) * K * γ ^ (-(3 / 4) : ℝ) / (5 * d ^ 3))) ≤
      1 / 2 * Real.exp (-(2 * Λ * K))) ∧
    jd + 10 ≤ M ∧
    Creg * Real.exp (2 * Creg) * Real.exp (-(2 * ((M : ℝ) - jd - 4))) ≤ testProbability ε Λ / 4 ∧
    (2 * d * C₄ * 3 ^ (2 * d)) ^ q * (3 : ℝ) ^ (-(7 / 4 * q * M)) ≤
      2 * d * Real.exp (-decayExponent d Λ q) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hE := Real.exp_pos (-decayExponent d Λ q)
  have hb : (0 : ℝ) < 40 * (b + 10) := by positivity
  have h0 : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hα := (h0.sqrt.const_mul Cα).eventually_le_const
    (by rw [Real.sqrt_zero, mul_zero]; norm_num : Cα * √0 < 1 / 8)
  have hcnt := (h0.const_mul Ccnt).eventually_le_const
    (by rw [mul_zero]; positivity : Ccnt * 0 < ε / 10 / (40 * (b + 10)))
  have hall := (eventually_mul_rpow_le ((3 : ℝ) ^ (d * ((b : ℝ) + 2) * q)) (p := q / 4)
      (by positivity) hE).and <|
    ((tendsto_depth hΛ0).eventually_ge_atTop (b + 2)).and <|
    (eventually_interior hΛ0 (by positivity : 0 < ε / 10) (2 * d) (by positivity)).and <|
    hcnt.and <|
    (eventually_count (Λ := Λ) (by positivity : 0 < ε / 10 / (40 * ((b : ℝ) + 10))) hCcnt
      (by linarith only [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)] : 1 ≤ (b : ℝ) + 10) b).and <|
    (eventually_shells (Λ := Λ) (by positivity : 0 < c * (ε / 10) / (5 * (d : ℝ) ^ 3))).and <|
    ((tendsto_depth hΛ0).eventually_ge_atTop (jd + 10)).and <|
    (eventually_exp_depth hΛ0 two_pos (by rw [testProbability]; positivity :
      0 < testProbability ε Λ / 4) (Creg * Real.exp (2 * Creg)) (jd + 4)).and <|
    eventually_exp_depth hΛ0 (by positivity : 0 < 7 / 4 * q * Real.log 3)
      (by positivity : 0 < 2 * d * Real.exp (-decayExponent d Λ q))
      ((2 * d * C₄ * 3 ^ (2 * d)) ^ q) 0
  obtain ⟨u, hu, hall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hα.and hall)
  have hu : 0 < u := hu
  have hγ₁ : 0 < min (u / 2) (min γ' (1 / 256)) := by positivity
  have hlt : min (u / 2) (min γ' (1 / 256)) < u :=
    (min_le_left _ _).trans_lt (by linarith only [hu])
  refine ⟨_, hγ₁, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), (hall ⟨hγ₁, hlt⟩).1, fun γ hγ ↦ ?_⟩
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hall ⟨hγ.1, hγ.2.trans_lt hlt⟩
  refine ⟨mul_depth_le hΛ0.le hγ.1, h1, h2, h3, h4, h5, fun K hK ↦ ?_, h7, ?_, ?_⟩
  · refine le_of_eq_of_le (congrArg (2 ^ K * Real.exp ·) (congrArg Neg.neg ?_)) (h6 K hK)
    ring
  · rwa [← sub_sub] at h8
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine le_of_eq_of_le (congrArg ((2 * d * C₄ * 3 ^ (2 * d)) ^ q * Real.exp ·) ?_) h9
    ring

end ScalarMultifractal.WeightedRecursion
