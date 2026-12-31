module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # `EReal` lower limits of `log J(r) / log r` (`sections/06-floor.tex:93,97`)

Two deterministic transfer lemmas for `liminf_{r ↓ 0} log (J r) · (log r)⁻¹`: a bound
`J ≤ K r^β J₀` adds `β` to a lower bound of the exponent of `J₀` (`lrexp_exponent_mul_le`), and a
bound `J ≤ J₀^q` multiplies it by `q` (`lrexp_exponent_pow_le`). The junk value `log 0 = ⊥`,
`⊥ · (negative) = ⊤` is handled by the `EReal` algebra of `lrexp_mul_log_inv`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace LagrangianIntermittency

/-- For `0 < r < 1`, the sign of `(log r)⁻¹` is negative: the standing situation of Step 1. -/
private lemma lrexp_inv_log_neg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : (Real.log r)⁻¹ < 0 :=
  inv_lt_zero.2 (Real.log_neg h0 h1)

/-- Eventually as `r ↓ 0`: `0 < r`, `r < 1` (so `log r < 0`) and `|M (log r)⁻¹| < ε`. -/
theorem lrexp_eventually_small (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ |M * (Real.log r)⁻¹| < ε := by
  have hc : Tendsto (fun r : ℝ ↦ M * (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 (M * 0)) :=
    (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).const_mul M
  rw [mul_zero] at hc
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ),
    (hc.eventually (Metric.ball_mem_nhds 0 hε))] with r h0 h1 h2
  exact ⟨h0, h1.2, by simpa using h2⟩

/-- `(L + y) c = L c + y c` for real `L`, `c < 0` and `y ∈ EReal` (junk values included). -/
private lemma lrexp_add_mul_neg (L : ℝ) {c : ℝ} (hc : c < 0) (y : EReal) :
    ((L : EReal) + y) * (c : EReal) = ((L * c : ℝ) : EReal) + y * (c : EReal) := by
  induction y using EReal.rec with
  | bot => rw [EReal.add_bot, EReal.bot_mul_coe_of_neg hc, EReal.coe_add_top]
  | top => simp [EReal.top_mul_coe_of_neg hc]
  | coe y => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add]; congr 1; ring

/-- The transfer lemma for the bound `J ≤ K r^β J₀`: it adds `β` to a lower bound `a` of the lower
limit of `log J₀ (log r)⁻¹`. -/
theorem lrexp_exponent_mul_le {J J₀ : ℝ → ℝ≥0∞} {K β a : ℝ} (hK : 0 < K)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, J r ≤ ENNReal.ofReal (K * r ^ β) * J₀ r)
    (ha : (a : EReal) ≤ liminf (fun r : ℝ ↦ ENNReal.log (J₀ r) * ((Real.log r)⁻¹ : ℝ))
      (𝓝[>] 0)) :
    ((a + β : ℝ) : EReal) ≤ liminf (fun r : ℝ ↦ ENNReal.log (J r) * ((Real.log r)⁻¹ : ℝ))
      (𝓝[>] 0) := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨t, hct, htl⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have ht : t < a + β := by exact_mod_cast htl
  set δ := a + β - t with hδ
  have hδ0 : 0 < δ := by linarith
  have h2 : ((a - δ / 2 : ℝ) : EReal) < liminf (fun r : ℝ ↦ ENNReal.log (J₀ r) *
      ((Real.log r)⁻¹ : ℝ)) (𝓝[>] 0) := lt_of_lt_of_le (by exact_mod_cast (by linarith)) ha
  refine hct.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h, eventually_lt_of_lt_liminf h2 (by isBoundedDefault),
    lrexp_eventually_small (Real.log K) (half_pos hδ0)] with r h1 h2 ⟨h3, h4, h5⟩
  have hc : (Real.log r)⁻¹ < 0 := lrexp_inv_log_neg h3 h4
  have hKr : 0 < K * r ^ β := by positivity
  have e1 := ENNReal.log_le_log h1
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hKr, Real.log_mul hK.ne' (by positivity),
    Real.log_rpow h3] at e1
  have h6 : -(δ / 2) < Real.log K * (Real.log r)⁻¹ := by
    have := (abs_lt.1 h5).1
    linarith
  have h7 : Real.log r * (Real.log r)⁻¹ = 1 := mul_inv_cancel₀ (Real.log_neg h3 h4).ne
  calc (t : EReal) ≤ (((Real.log K + β * Real.log r) * (Real.log r)⁻¹ : ℝ) : EReal) +
        ((a - δ / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        refine EReal.coe_le_coe_iff.2 ?_
        have : (Real.log K + β * Real.log r) * (Real.log r)⁻¹ =
          Real.log K * (Real.log r)⁻¹ + β * (Real.log r * (Real.log r)⁻¹) := by ring
        rw [this, h7]; linarith
    _ ≤ (((Real.log K + β * Real.log r) * (Real.log r)⁻¹ : ℝ) : EReal) +
        ENNReal.log (J₀ r) * (((Real.log r)⁻¹ : ℝ) : EReal) := add_le_add_right h2.le _
    _ = (((Real.log K + β * Real.log r : ℝ) : EReal) +
        ENNReal.log (J₀ r)) * (((Real.log r)⁻¹ : ℝ) : EReal) :=
        (lrexp_add_mul_neg _ hc _).symm
    _ ≤ ENNReal.log (J r) * (((Real.log r)⁻¹ : ℝ) : EReal) :=
        EReal.mul_le_mul_of_nonpos_right e1 (EReal.coe_nonpos.2 hc.le)

/-- The transfer lemma for the bound `J ≤ J₀^q`, `q > 0`: it multiplies a lower bound `a` of the lower
limit of `log J₀ (log r)⁻¹` by `q`. -/
theorem lrexp_exponent_pow_le {J J₀ : ℝ → ℝ≥0∞} {q a : ℝ} (hq : 0 < q)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, J r ≤ J₀ r ^ q)
    (ha : (a : EReal) ≤ liminf (fun r : ℝ ↦ ENNReal.log (J₀ r) * ((Real.log r)⁻¹ : ℝ))
      (𝓝[>] 0)) :
    ((q * a : ℝ) : EReal) ≤ liminf (fun r : ℝ ↦ ENNReal.log (J r) * ((Real.log r)⁻¹ : ℝ))
      (𝓝[>] 0) := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨t, hct, htl⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have ht : t / q < a := by
    rw [div_lt_iff₀ hq]; have : t < q * a := by exact_mod_cast htl
    linarith
  have h2 : ((t / q : ℝ) : EReal) < liminf (fun r : ℝ ↦ ENNReal.log (J₀ r) *
      ((Real.log r)⁻¹ : ℝ)) (𝓝[>] 0) := lt_of_lt_of_le (by exact_mod_cast ht) ha
  refine hct.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h, eventually_lt_of_lt_liminf h2 (by isBoundedDefault),
    self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r h1 h2 h3 h4
  have hc : (Real.log r)⁻¹ < 0 := lrexp_inv_log_neg h3 h4.2
  calc (t : EReal) = (q : EReal) * ((t / q : ℝ) : EReal) := by
        rw [← EReal.coe_mul]; congr 1; field_simp
    _ ≤ (q : EReal) * (ENNReal.log (J₀ r) * (((Real.log r)⁻¹ : ℝ) : EReal)) :=
        mul_le_mul_of_nonneg_left h2.le (EReal.coe_nonneg.2 hq.le)
    _ = ENNReal.log (J₀ r ^ q) * (((Real.log r)⁻¹ : ℝ) : EReal) := by
        rw [ENNReal.log_rpow, mul_assoc]
    _ ≤ ENNReal.log (J r) * (((Real.log r)⁻¹ : ℝ) : EReal) :=
        EReal.mul_le_mul_of_nonpos_right (ENNReal.log_le_log h1) (EReal.coe_nonpos.2 hc.le)

end LagrangianIntermittency
