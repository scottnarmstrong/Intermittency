module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuenchedIntermittency.Ext.Upd.Annulus.AnnularSeries

/-! # The two ranges of the annular union bound

Below the cutoff use the sharp cell tail. Above it the two terms of the
basic cell tail absorb the geometric cell count, with an exponential
remainder in the inverse intensity.
-/

public section

open scoped ENNReal

namespace QuenchedIntermittency

private theorem floor_half_le {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋ : ℝ) :=
  by linarith only [hx, Int.lt_floor_add_one x]

private theorem quarter_root_ge_self {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    γ ≤ Real.sqrt (Real.sqrt γ) := by
  have hs : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ₁
  have h₁ : γ ≤ Real.sqrt γ :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right hγ₁ hγ.le])
  exact h₁.trans (Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg γ)]))

/-- Sum the cell probability estimates with the annular count and the
prescribed geometric allocations. -/
theorem annular_cell_series (d : ℕ) (hd : 1 ≤ d) {A C₆ C₇ c₂ c₅ c₆ ε : ℝ}
    (hA : 1 ≤ A) (hC₆ : 1 ≤ C₆)
    (hc₂ : 0 < c₂) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C₈ C₁₀ c₄ c₅' c₇ : ℝ,
      1 ≤ C₈ ∧ 1 ≤ C₁₀ ∧ 0 < c₄ ∧ c₄ ≤ 1 ∧ 0 < c₅' ∧ c₅' ≤ 1 ∧ 0 < c₇ ∧ c₇ ≤ 1 ∧
      C₇ ≤ (1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))) * C₈ ∧
      ∀ {γ K M : ℝ}, 0 < γ → γ ≤ 1 → 1 ≤ M → C₈ * M ≤ K →
      ∀ b : ℕ → ℝ≥0∞,
        let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
        let k (i : ℕ) := a * (3 : ℝ) ^ ((i : ℝ) / 128) * K
        let u i := k i * Real.sqrt γ
        (∀ i, C₇ * M ≤ k i → u i ≤ ε →
          b i ≤ ENNReal.ofReal
            (A * Real.exp (-(c₂ * (k i)^2 *
                (3 : ℝ) ^ ((d : ℤ) * ⌊k i / (C₆ * M)⌋))) + 2 * Real.exp (-(c₅ / γ)))) →
        (∀ i, ε < u i → b i ≤ ENNReal.ofReal (A * Real.exp (-(c₆ * (u i)^2 / γ)) +
          A * Real.exp (-(c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ))))) →
        (∑' i : ℕ, (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i) ≤ ENNReal.ofReal
          (C₁₀ * Real.exp (-(c₄ * K^2 * (3 : ℝ) ^ (c₅' * K / M))) +
            C₁₀ * Real.exp (-(c₇ / γ))) := by
  let a := 1 - (3 : ℝ) ^ (-(1 / 128 : ℝ))
  have ha : 0 < a := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let p := (3 : ℝ) ^ (1 / 256 : ℝ)
  let g := (3 : ℝ) ^ d
  have hp : 1 < p := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num)
  have hg₀ : 0 ≤ g := zero_le_one.trans hg
  have hlogp : 0 < Real.log p := Real.log_pos hp
  let T := 1 + Real.log (2 * g) / Real.log p
  have hT : 1 ≤ T := by
    have hlog : 0 ≤ Real.log (2 * g) := Real.log_nonneg (by linarith only [hg])
    dsimp only [T]
    linarith only [div_nonneg hlog hlogp.le]
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hsum (x : ℝ) (hx : T ≤ x) :
      (∑' i : ℕ, ENNReal.ofReal (g ^ i * Real.exp (-(x * p ^ i)))) ≤
        ENNReal.ofReal (2 * Real.exp (-x)) := by
    refine weighted_exponential_series hp hg₀ (hT₀.le.trans hx) ?_
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm g, ← Real.exp_log (show 0 < 2 * g by positivity)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hx hlogp.le
    have he : T * Real.log p = Real.log p + Real.log (2 * g) := by
      dsimp only [T]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hlogp.ne']
    linarith only [h, he, hlogp]
  let c₄ := min 1 (c₂ * a^2)
  let c₅' := min 1 (max 1 (d : ℝ) * a / (2 * C₆))
  let c₇ := min 1 (min (c₅ / 2) (min (c₆ * ε^2 / 2) (c₆^2 * Real.sqrt ε / 2)))
  have hc₄ : 0 < c₄ := lt_min one_pos (by positivity)
  have hc₅' : 0 < c₅' := lt_min one_pos (by positivity)
  have hc₇ : 0 < c₇ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let C₈ := max (max (C₇ / a) (2 * C₆ / a))
    (1 + T / c₄ + 2 * T / (c₆ * a^2) + (2 * T / c₆^2)^2 / a)
  have hC₈ : 1 ≤ C₈ := by
    have hsum' : 0 ≤ T / c₄ + 2 * T / (c₆ * a^2) + (2 * T / c₆^2)^2 / a := by positivity
    exact (by linarith only [hsum'] : 1 ≤ 1 + T / c₄ + 2 * T / (c₆ * a^2) + (2 * T / c₆^2)^2 / a).trans
      (le_max_right _ _)
  let m := 256 * (d + 1)
  let R := 2 * a⁻¹ ^ m * (m.factorial : ℝ) * ((c₅ / 2)⁻¹) ^ m
  let C₁₀ := g^2 * (4 * A + 2 * R)
  have hC₁₀ : 1 ≤ C₁₀ := by
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (by nlinarith only [hA, hR])
  refine ⟨C₈, C₁₀, c₄, c₅', c₇, hC₈, hC₁₀, hc₄, min_le_left _ _, hc₅',
    min_le_left _ _, hc₇, min_le_left _ _, ?_, ?_⟩
  · have hh : C₇ / a ≤ C₈ := (le_max_left (C₇ / a) (2 * C₆ / a)).trans (le_max_left _ _)
    change C₇ ≤ a * C₈
    rw [mul_comm a]
    exact (div_le_iff₀ ha).1 hh
  intro γ K M hγ hγ₁ hM hK b a' k u hBasicSharp hBasic
  have hK₁ : C₈ ≤ K := (le_mul_of_one_le_right (zero_le_one.trans hC₈) hM).trans hK
  have hKpos : 0 < K := zero_lt_one.trans_le (hC₈.trans hK₁)
  have hKsq : K ≤ K^2 := by nlinarith only [hC₈.trans hK₁, sq_nonneg (K - 1)]
  have he (i : ℕ) : (3 : ℝ) ^ ((i : ℝ) / 128) = p ^ (2 * i) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have hk (i : ℕ) : k i = a * K * (p ^ i)^2 := by
    dsimp only [k]
    rw [he, Nat.mul_comm, pow_mul]
    ring
  have hki (i : ℕ) : a * K ≤ k i := by
    rw [hk]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hp.le))
  have hu (i : ℕ) : 0 < u i := by dsimp only [u]; rw [hk]; positivity
  have hx (i : ℕ) : k i ^ 2 ≥ a^2 * K^2 * p^i := by
    rw [hk, mul_pow, mul_pow]
    have hi : 1 ≤ p ^ i := one_le_pow₀ hp.le
    have hh := pow_le_pow_right₀ hi (by norm_num : (1 : ℕ) ≤ 2 * 2)
    rw [pow_one, pow_mul] at hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ a^2 * K^2 by positivity)
  have hthreshold {c : ℝ} (hc : c / a ≤ C₈) : c * M ≤ a * K := by
    calc
      _ ≤ (C₈ * a) * M := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hc) (zero_le_one.trans hM)
      _ = a * (C₈ * M) := by ring
      _ ≤ a * K := mul_le_mul_of_nonneg_left hK ha.le
  let X := c₄ * K^2 * (3 : ℝ) ^ (c₅' * K / M)
  let G := c₆ * a^2 * K^2 / 2
  let J := c₆^2 * Real.sqrt (a * K) / 2
  let rG := c₆ * ε^2 / 2
  let rJ := c₆^2 * Real.sqrt ε / 2
  have hsplitK := (le_max_right _ (1 + T / c₄ + 2 * T / (c₆ * a^2) + (2 * T / c₆^2)^2 / a)).trans hK₁
  have hKparts : T / c₄ ≤ K ∧ 2 * T / (c₆ * a^2) ≤ K ∧ (2 * T / c₆^2)^2 / a ≤ K := by
    have h1 : 0 ≤ T / c₄ := by positivity
    have h2 : 0 ≤ 2 * T / (c₆ * a^2) := by positivity
    have h3 : 0 ≤ (2 * T / c₆^2)^2 / a := by positivity
    exact ⟨by linarith only [hsplitK, h2, h3], by linarith only [hsplitK, h1, h3],
      by linarith only [hsplitK, h1, h2]⟩
  have hXT : T ≤ X := by
    have h := (div_le_iff₀ hc₄).1 hKparts.1
    have hpow : 1 ≤ (3 : ℝ) ^ (c₅' * K / M) := Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [X]
    exact (by linarith only [h, mul_le_mul_of_nonneg_left hKsq hc₄.le] : T ≤ c₄ * K^2).trans
      (le_mul_of_one_le_right (by positivity) hpow)
  have hGT : T ≤ G := by
    have h := (div_le_iff₀ (by positivity : 0 < c₆ * a^2)).1 hKparts.2.1
    dsimp only [G]
    nlinarith only [h, mul_le_mul_of_nonneg_left hKsq (show 0 ≤ c₆ * a^2 by positivity)]
  have hJT : T ≤ J := by
    have h := (div_le_iff₀ ha).1 hKparts.2.2
    have hs := Real.le_sqrt_of_sq_le (show (2 * T / c₆^2)^2 ≤ a * K by linarith only [h])
    have hh := (div_le_iff₀ (by positivity : 0 < c₆^2)).1 hs
    dsimp only [J]
    nlinarith only [hh]
  have hLow (i : ℕ) (hi : u i ≤ ε) : p ^ i ≤ a⁻¹ / γ := by
    have hsmall : a * (p^i)^2 * (K * Real.sqrt γ) ≤ 1 := by
      have hh := hi.trans hε₁
      simpa only [u, hk, mul_assoc, mul_comm K, mul_left_comm] using hh
    have hG : γ ≤ Real.sqrt γ :=
      Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right hγ₁ hγ.le])
    have hKγ : γ ≤ K * Real.sqrt γ :=
      hG.trans (le_mul_of_one_le_left (Real.sqrt_nonneg γ) (hC₈.trans hK₁))
    have h := mul_le_mul_of_nonneg_left hKγ (show 0 ≤ a * (p^i)^2 by positivity)
    have hpi : p^i ≤ (p^i)^2 := by
      have hp' : 1 ≤ p^i := one_le_pow₀ hp.le
      nlinarith only [hp', sq_nonneg (p^i - 1)]
    apply (le_div_iff₀ hγ).2
    rw [inv_eq_one_div]
    apply (le_div_iff₀ ha).2
    calc
      _ = a * (p^i) * γ := by ring
      _ ≤ a * (p^i)^2 * γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi ha.le) hγ.le
      _ ≤ _ := h.trans hsmall
  have hm : g ≤ p ^ m / 2 := by
    have hm' : p ^ m = 3 ^ (d + 1) := by
      dsimp only [m]
      rw [pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hm', pow_succ]
    dsimp only [g]
    nlinarith only [hg]
  have hsharp (i : ℕ) : c₂ * (k i)^2 * (3 : ℝ) ^ ((d : ℤ) * ⌊k i / (C₆ * M)⌋) ≥ X * p^i := by
    have hfrac : 2 ≤ k i / (C₆ * M) := by
      have haK : 2 * C₆ * M ≤ a * K :=
        hthreshold ((le_max_right (C₇ / a) _).trans (le_max_left _ _))
      exact (le_div_iff₀ (by positivity)).2 (by linarith only [haK.trans (hki i)])
    have hf := floor_half_le hfrac
    have hdpos : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hdm : max 1 (d : ℝ) = d := max_eq_right (by exact_mod_cast hd)
    have hdL : c₅' * K / M ≤ (d : ℝ) * ((⌊k i / (C₆ * M)⌋ : ℤ) : ℝ) := by
      have hconst : c₅' ≤ (d : ℝ) * a / (2 * C₆) := (min_le_right _ _).trans_eq (by rw [hdm])
      have h := mul_le_mul_of_nonneg_right hconst (show 0 ≤ K / M by positivity)
      have hk' := div_le_div_of_nonneg_right (hki i) (show 0 ≤ 2 * (C₆ * M) by positivity)
      calc
        _ ≤ ((d : ℝ) * a / (2 * C₆)) * (K / M) := (by rw [mul_div_assoc]; exact h)
        _ = (d : ℝ) * ((a * K) / (2 * (C₆ * M))) := by ring
        _ ≤ (d : ℝ) * (k i / (C₆ * M) / 2) :=
          mul_le_mul_of_nonneg_left (hk'.trans_eq (by ring)) hdpos
        _ ≤ _ := mul_le_mul_of_nonneg_left hf hdpos
    have hpow : (3 : ℝ) ^ (c₅' * K / M) ≤ (3 : ℝ) ^ ((d : ℤ) * ⌊k i / (C₆ * M)⌋) := by
      rw [← Real.rpow_intCast]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdL
    dsimp only [X]
    calc
      _ = (c₄ * (K^2 * p^i)) * (3 : ℝ) ^ (c₅' * K / M) := by ring
      _ ≤ _ := mul_le_mul
        ((mul_le_mul_of_nonneg_right (min_le_right 1 (c₂ * a^2)) (by positivity)).trans
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hx i) hc₂.le))
        hpow (by positivity) (by positivity)
  have hGauss (i : ℕ) (hi : ε < u i) : rG / γ + G * p^i ≤ c₆ * (u i)^2 / γ := by
    have h₁ := pow_le_pow_left₀ hε.le hi.le 2
    have h₂ : (u i)^2 / γ = (k i)^2 := by dsimp only [u]; rw [mul_pow, Real.sq_sqrt hγ.le, mul_div_cancel_right₀ _ hγ.ne']
    have h₃ := div_le_div_of_nonneg_right h₁ hγ.le
    have h₄ := hx i
    calc
      _ = (c₆ / 2) * (ε^2 / γ) + (c₆ / 2) * (a^2 * K^2 * p^i) := by
        dsimp only [rG, G]
        ring
      _ ≤ (c₆ / 2) * ((u i)^2 / γ) + (c₆ / 2) * (k i)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
          (mul_le_mul_of_nonneg_left h₄ (by positivity))
      _ = _ := by rw [← h₂]; ring
  have hHalf (i : ℕ) (hi : ε < u i) :
      rJ / γ + J * p^i ≤ c₆ * (u i) ^ (1 / 2 : ℝ) * Real.exp (c₆ / γ) := by
    have hexp : c₆ / γ ≤ Real.exp (c₆ / γ) := by linarith only [Real.add_one_le_exp (c₆ / γ)]
    have h₁ := mul_le_mul (Real.sqrt_le_sqrt hi.le) hexp (by positivity) (Real.sqrt_nonneg _)
    have hu' : Real.sqrt (u i) = (Real.sqrt (a * K) * p^i) * Real.sqrt (Real.sqrt γ) := by
      dsimp only [u]
      rw [hk, Real.sqrt_mul (by positivity : 0 ≤ a * K * (p^i)^2),
        Real.sqrt_mul (by positivity : 0 ≤ a * K), Real.sqrt_sq (by positivity)]
    have h₂ : Real.sqrt (a * K) * p^i * c₆ ≤ Real.sqrt (u i) * Real.exp (c₆ / γ) := by
      rw [hu']
      have h := mul_le_mul (quarter_root_ge_self hγ hγ₁) hexp (by positivity)
        (Real.sqrt_nonneg _)
      have heq : γ * (c₆ / γ) = c₆ := by field_simp
      rw [heq] at h
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sqrt (a * K) * p^i by positivity)
    rw [← Real.sqrt_eq_rpow]
    dsimp only [rJ, J]
    have h₃ := mul_le_mul_of_nonneg_left h₁ hc₆.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hc₆.le
    have heq : c₆^2 * Real.sqrt ε / 2 / γ = c₆ * (Real.sqrt ε * (c₆ / γ)) / 2 := by ring
    rw [heq]
    nlinarith only [h₃, h₄]
  let F (i : ℕ) := ENNReal.ofReal (g ^ i * Real.exp (-(X * p ^ i)))
  let G' (i : ℕ) := ENNReal.ofReal (g ^ i * Real.exp (-(G * p ^ i)))
  let J' (i : ℕ) := ENNReal.ofReal (g ^ i * Real.exp (-(J * p ^ i)))
  let V (i : ℕ) := if p ^ i ≤ a⁻¹ / γ then ENNReal.ofReal (g ^ i * Real.exp (-(c₅ / γ))) else 0
  have hterm (i : ℕ) : (3 : ℝ≥0∞) ^ (d * (i + 2)) * b i ≤ (ENNReal.ofReal (g^2)) *
      (ENNReal.ofReal A * F i + 2 * V i +
        ENNReal.ofReal (A * Real.exp (-(rG / γ))) * G' i +
        ENNReal.ofReal (A * Real.exp (-(rJ / γ))) * J' i) := by
    have hgo : ENNReal.ofReal g = (3 : ℝ≥0∞) ^ d := by
      dsimp only [g]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    have hcard : (3 : ℝ≥0∞) ^ (d * (i + 2)) = ENNReal.ofReal (g^2) * ENNReal.ofReal (g^i) := by
      rw [Nat.mul_add, pow_add, pow_mul, pow_mul, ENNReal.ofReal_pow hg₀, ENNReal.ofReal_pow hg₀,
        hgo, mul_comm]
    rw [hcard, mul_assoc]
    apply mul_le_mul_right
    have mul_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
        (hh : b i ≤ ENNReal.ofReal (r + s)) :
        ENNReal.ofReal (g^i) * b i ≤ ENNReal.ofReal (g^i * r) + ENNReal.ofReal (g^i * s) := by
      refine (mul_le_mul_right hh _).trans_eq ?_
      rw [ENNReal.ofReal_add hr hs, mul_add, ENNReal.ofReal_mul (pow_nonneg hg₀ _),
        ENNReal.ofReal_mul (pow_nonneg hg₀ _)]
    by_cases hi : u i ≤ ε
    · have hC₇i : C₇ * M ≤ k i :=
        (hthreshold ((le_max_left (C₇ / a) _).trans (le_max_left _ _))).trans (hki i)
      refine (mul_bound (by positivity) (by positivity) (hBasicSharp i hC₇i hi)).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      apply add_le_add
      · dsimp only [F]
        rw [← ENNReal.ofReal_mul (zero_le_one.trans hA)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (hsharp i))) (by positivity)) (by positivity)
      · dsimp only [V]
        rw [ite_eq_left (hLow i hi)]
        have hh : g^i * (2 * Real.exp (-(c₅ / γ))) = 2 * (g^i * Real.exp (-(c₅ / γ))) := by ring
        rw [hh, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    · have hi' := lt_of_not_ge hi
      have h₁ := Real.exp_le_exp.mpr (neg_le_neg (hGauss i hi'))
      have h₂ := Real.exp_le_exp.mpr (neg_le_neg (hHalf i hi'))
      rw [neg_add, Real.exp_add] at h₁ h₂
      refine (mul_bound (by positivity) (by positivity) (hBasic i hi')).trans ?_
      rw [add_assoc]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity :
        0 ≤ ENNReal.ofReal A * F i + 2 * V i))
      dsimp only [G', J']
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A * Real.exp (-(rG / γ))),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * Real.exp (-(rJ / γ)))]
      apply add_le_add
      · apply ENNReal.ofReal_le_ofReal
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A * g^i by positivity)
      · apply ENNReal.ofReal_le_ofReal
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A * g^i by positivity)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right (hsum _ hXT) _) (mul_le_mul_right
      (weighted_truncated_exponential_series hp hg₀ (inv_pos.mpr ha) hc₅ m hm hγ) _))
    (mul_le_mul_right (hsum _ hGT) _)) (mul_le_mul_right (hsum _ hJT) _)) _).trans ?_
  have hcg : c₇ ≤ rG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcj : c₇ ≤ rJ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcv : c₇ ≤ c₅ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have exp_mono (r : ℝ) (hr : c₇ ≤ r) : Real.exp (-(r / γ)) ≤ Real.exp (-(c₇ / γ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hr hγ.le))
  have hG₁ : Real.exp (-G) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hT₀.le.trans hGT))
  have hJ₁ : Real.exp (-J) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hT₀.le.trans hJT))
  simp only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ A),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have h1 : A * (2 * Real.exp (-X)) ≤ (4 * A + 2 * R) * Real.exp (-X) := by
    rw [show A * (2 * Real.exp (-X)) = (2 * A) * Real.exp (-X) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hA, hR]) (Real.exp_pos _).le
  have h2 : 2 * (R * Real.exp (-((c₅ / 2) / γ))) ≤ (2 * R) * Real.exp (-(c₇ / γ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_mono _ hcv) (by positivity)
  have h3 : (A * Real.exp (-(rG / γ))) * (2 * Real.exp (-G)) ≤
      (2 * A) * Real.exp (-(c₇ / γ)) := by
    calc
      _ = (2 * A) * (Real.exp (-(rG / γ)) * Real.exp (-G)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.exp_pos _).le hG₁).trans
        (exp_mono _ hcg)) (by positivity)
  have h4 : (A * Real.exp (-(rJ / γ))) * (2 * Real.exp (-J)) ≤
      (2 * A) * Real.exp (-(c₇ / γ)) := by
    calc
      _ = (2 * A) * (Real.exp (-(rJ / γ)) * Real.exp (-J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.exp_pos _).le hJ₁).trans
        (exp_mono _ hcj)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
    (sq_nonneg g)).trans_eq ?_
  dsimp only [C₁₀]
  ring

end QuenchedIntermittency
