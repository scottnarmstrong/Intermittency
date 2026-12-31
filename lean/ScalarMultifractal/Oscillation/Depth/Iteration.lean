module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Iteration of the oscillation recursion

`sections/06-pressure.tex:126` (Step 4 of the proof of Proposition 6.5(a)). The recursion
`V(m, K) ≤ a (m+3)^C S(m)^{1/p} + ½ V(m', K^{+c 3^{-m'}})`, `m' < m`, is applied at `m, m', m'', …` until the next
depth falls below `m₁`. The depths are distinct, so the enlarged sets lie in the neighbourhood of `K` of radius
`c ∑_{k ≥ m₁} 3^{-k} = (3/2) c 3^{-m₁}`, and the geometric factors sum to `2`.
-/

public section

open Filter Metric Topology
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

variable {E : Type*} [PseudoMetricSpace E] [ProperSpace E]

/-- The iteration, with a bound `G` of the terms added at the depths up to `m` and a bound `M` at the last depth. -/
private theorem le_of_recursion {c : ℝ} (hc : 0 ≤ c) {m₁ : ℕ} {next : ℕ → ℕ} (hnext : ∀ m, m₁ ≤ m → next m < m)
    {K₁ : Set E} {V : ℕ → Set E → ℝ≥0∞} {F : ℕ → ℝ≥0∞} {M G : ℝ≥0∞}
    (hlast : ∀ m, m₁ ≤ m → next m < m₁ → ∀ K' ⊆ K₁, V m K' ≤ M)
    (hrec : ∀ m, m₁ ≤ next m → ∀ K', IsCompact K' → cthickening (c * (3 : ℝ) ^ (-(next m : ℤ))) K' ⊆ K₁ →
      V m K' ≤ F m + 2⁻¹ * V (next m) (cthickening (c * (3 : ℝ) ^ (-(next m : ℤ))) K')) (m : ℕ) :
    m₁ ≤ m → (∀ k, m₁ ≤ k → k ≤ m → F k ≤ G) → ∀ K', IsCompact K' →
      cthickening (3 / 2 * c * ((3 : ℝ) ^ (-(m₁ : ℤ)) - (3 : ℝ) ^ (-(m : ℤ)))) K' ⊆ K₁ → V m K' ≤ 2 * G + M := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hF K' hK' hsub
    by_cases hn : next m < m₁
    · exact (hlast m hm hn K' ((self_subset_cthickening K').trans hsub)).trans le_add_self
    push Not at hn
    have hlt := hnext m hm
    set n := next m
    have h3 : 3 * (3 : ℝ) ^ (-(m : ℤ)) ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn1 : (3 : ℝ) ^ (-(n : ℤ)) ≤ (3 : ℝ) ^ (-(m₁ : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn0 : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hr : 0 ≤ 3 / 2 * c * ((3 : ℝ) ^ (-(m₁ : ℤ)) - (3 : ℝ) ^ (-(n : ℤ))) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hn1)
    have hsub' : cthickening (3 / 2 * c * ((3 : ℝ) ^ (-(m₁ : ℤ)) - (3 : ℝ) ^ (-(n : ℤ))))
        (cthickening (c * (3 : ℝ) ^ (-(n : ℤ))) K') ⊆ K₁ := by
      refine ((cthickening_cthickening_subset hr (by positivity) K').trans (cthickening_mono ?_ K')).trans hsub
      nlinarith only [mul_le_mul_of_nonneg_left h3 hc]
    have h := ih n hlt hn (fun k hk hkn ↦ hF k hk (hkn.trans hlt.le)) _ hK'.cthickening hsub'
    calc V m K' ≤ G + 2⁻¹ * (2 * G + M) := (hrec m hn K' hK' ((self_subset_cthickening _).trans hsub')).trans
          (add_le_add (hF m hm le_rfl) (mul_le_mul' le_rfl h))
      _ = 2 * G + 2⁻¹ * M := by
          rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul, add_assoc]
      _ ≤ 2 * G + M := by
          gcongr
          exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 one_le_two)

/-- **Step 4, the iteration.** Let `V(m, K')` satisfy the recursion for the depths `m` with `next m ≥ m₁` and the compact
sets `K'` whose enlargement lies in `K₁`, and the crude bound `V(m, K') ≤ C₀ 3^m`; let `m ≤ M₀` whenever `next m < m₁`
(the last depth), and let `K₁` contain the neighbourhood of `K` of radius `c ∑_{k ≥ m₁} 3^{-k}`. Then
`V(m, K)^p ≤ C_K (m+3)^{C_K} S(m)` for all `m ≥ m₁`, with `C_K` uniform in `p ∈ [1, P₁]`, `V` and `S`. -/
theorem exists_rpow_le_of_recursion {a C C₀ c P₁ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    {m₁ M₀ : ℕ} {next : ℕ → ℕ} (hnext : ∀ m, m₁ ≤ m → next m < m) (hM₀ : ∀ m, next m < m₁ → m ≤ M₀) :
    ∃ CK : ℝ, 0 < CK ∧ ∀ K K₁ : Set E, IsCompact K → cthickening (3 / 2 * c * (3 : ℝ) ^ (-(m₁ : ℤ))) K ⊆ K₁ →
      ∀ p ∈ Set.Icc 1 P₁, ∀ (V : ℕ → Set E → ℝ≥0∞) (S : ℕ → ℝ≥0∞),
        (∀ k m, m₁ ≤ k → k ≤ m → S k ≤ S m) → (∀ m, m₁ ≤ m → ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ S m) →
        (∀ m, m₁ ≤ m → ∀ K' ⊆ K₁, V m K' ≤ ENNReal.ofReal (C₀ * 3 ^ m)) →
        (∀ m, m₁ ≤ next m → ∀ K', IsCompact K' → cthickening (c * (3 : ℝ) ^ (-(next m : ℤ))) K' ⊆ K₁ →
          V m K' ≤ ENNReal.ofReal (a * ((m : ℝ) + 3) ^ C) * S m ^ (1 / p) +
            2⁻¹ * V (next m) (cthickening (c * (3 : ℝ) ^ (-(next m : ℤ))) K')) →
        ∀ m, m₁ ≤ m → V m K ^ p ≤ ENNReal.ofReal (CK * ((m : ℝ) + 3) ^ CK) * S m := by
  set b : ℝ := 2 * a + 4 / 3 * (C₀ * 3 ^ M₀) + 1 with hb
  have hb1 : 1 ≤ b := by rw [hb]; have : 0 ≤ C₀ * (3 : ℝ) ^ M₀ := by positivity
                         linarith
  have hb0 : 0 < b := by linarith
  refine ⟨b ^ P₁ + C * |P₁|, by positivity, fun K K₁ hK hKK p hp V S hS hS0 hcr hrec m hm ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith [m.cast_nonneg (α := ℝ)]
  have hmC : (1 : ℝ) ≤ ((m : ℝ) + 3) ^ C := Real.one_le_rpow hm1 hC
  have hroot : ENNReal.ofReal (3 / 4) ≤ S m ^ (1 / p) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hp0, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
    exact hS0 m hm
  have h := le_of_recursion hc hnext (M := ENNReal.ofReal (C₀ * 3 ^ M₀))
    (G := ENNReal.ofReal (a * ((m : ℝ) + 3) ^ C) * S m ^ (1 / p))
    (fun k hk hkn K' hK' ↦ (hcr k hk K' hK').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hM₀ k hkn)) hC₀))) hrec m hm
    (fun k hk hkm ↦ by
      have := hS k m hk hkm
      gcongr) K hK ((cthickening_mono (by
        have : 0 ≤ 3 / 2 * c * (3 : ℝ) ^ (-(m : ℤ)) := by positivity
        linarith) K).trans hKK)
  have hV : V m K ≤ ENNReal.ofReal (b * ((m : ℝ) + 3) ^ C) * S m ^ (1 / p) := by
    have hM : ENNReal.ofReal (C₀ * 3 ^ M₀) ≤ ENNReal.ofReal (4 / 3 * (C₀ * 3 ^ M₀)) * S m ^ (1 / p) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hroot)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (h.trans (add_le_add le_rfl hM)).trans ?_
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    have : 0 ≤ C₀ * (3 : ℝ) ^ M₀ := by positivity
    rw [hb]
    nlinarith
  calc V m K ^ p ≤ (ENNReal.ofReal (b * ((m : ℝ) + 3) ^ C) * S m ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hV hp0.le
    _ = ENNReal.ofReal ((b * ((m : ℝ) + 3) ^ C) ^ p) * S m := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    _ ≤ _ := by
        gcongr
        rw [Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul (by positivity)]
        have hP : C * p ≤ C * |P₁| := mul_le_mul_of_nonneg_left (hp.2.trans (le_abs_self _)) hC
        have hbP := Real.rpow_le_rpow_of_exponent_le hb1 hp.2
        have hbP0 : 0 < b ^ P₁ := by positivity
        have hCP : 0 ≤ C * |P₁| := by positivity
        exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by positivity) (by positivity)

/-- The next depth `m' = m - g(m) - j_d - 6`, `g(m) = h + ⌈2 log₃(9m + 10)⌉`, is smaller than `m`, and the depths `m`
with `m' < m₁` are bounded: the last depth of the iteration is bounded in terms of `m₁`, `h` and `j_d`. -/
theorem exists_lastDepth_le (h jd m₁ : ℕ) : ∃ M₀ : ℕ, ∀ m : ℕ,
    m - (h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉₊ + jd + 6) < m₁ → m ≤ M₀ := by
  have h1 : Tendsto (fun m : ℕ ↦ 9 * (m : ℝ) + 10) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).bound (show (0 : ℝ) < 1 / 36 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨max N (2 * (h + jd + m₁ + 8)), fun m hm ↦ ?_⟩
  by_contra! hlt
  have hmN := hN m (by omega)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at hmN
  have h10 : (1 : ℝ) ≤ 9 * (m : ℝ) + 10 := by linarith [m.cast_nonneg (α := ℝ)]
  rw [abs_of_nonneg (Real.log_nonneg h10), abs_of_nonneg (by linarith)] at hmN
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hb : Real.logb 3 (9 * (m : ℝ) + 10) ≤ Real.log (9 * (m : ℝ) + 10) :=
    div_le_self (Real.log_nonneg h10) hl3
  have hceil := Nat.ceil_lt_add_one (a := 2 * Real.logb 3 (9 * (m : ℝ) + 10))
    (mul_nonneg zero_le_two (Real.logb_nonneg (by norm_num) h10))
  have hm' : m < m₁ + (h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉₊ + jd + 6) := by omega
  have hmR : (m : ℝ) < m₁ + (h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉₊ + jd + 6) := by exact_mod_cast hm'
  have hm2 : (2 * (h + jd + m₁ + 8) : ℝ) < m := by exact_mod_cast (show 2 * (h + jd + m₁ + 8) < m by omega)
  linarith

end ScalarMultifractal.Oscillation.Depth
