module

public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import Mathlib.Analysis.Convex.Function
import QuenchedIntermittency.Ext.Upd.Mixing.LogRates
import QuenchedIntermittency.Common.Rates.LogRate
import Mathlib.Analysis.Convex.Continuous

/-! Convexity, power means, and extension from a countable dense set of orders. -/

public section

open Filter Set Topology
open QuenchedIntermittency.Common
open scoped ENNReal

namespace QuenchedIntermittency

/-- Power-mean inequalities make the upper logarithmic rate divided by the order nondecreasing. -/
theorem qmix_normalizedRate_mono {I : Set ℝ} {S : ℝ → ℕ → ℝ≥0∞}
    (hI : ∀ p ∈ I, 0 < p)
    (hpow : ∀ p ∈ I, ∀ q ∈ I, p ≤ q → ∀ k, S p k ≤ S q k ^ (p / q)) :
    MonotoneOn (fun p ↦ ((p⁻¹ : ℝ) : EReal) * upperLogRate (S p)) I := by
  intro p hp q hq hpq
  have hp0 := hI p hp
  have hq0 := hI q hq
  have h0 : (0 : EReal) ≤ ((p / q : ℝ) : EReal) := by exact_mod_cast (div_pos hp0 hq0).le
  have hs : upperLogRate (S p) ≤ ((p / q : ℝ) : EReal) * upperLogRate (S q) := by
    calc
      _ ≤ upperLogRate (fun k ↦ S q k ^ (p / q)) :=
        limsup_le_limsup (Eventually.of_forall fun k ↦ qicommon_logRate_mono (hpow p hp q hq hpq k) k)
      _ = _ := by
        simp only [upperLogRate, ENNReal.log_rpow, mul_assoc]
        exact EReal.limsup_const_mul_of_nonneg_of_ne_top h0 (EReal.coe_ne_top _)
  have heq : (((p⁻¹ : ℝ) : EReal) * ((p / q : ℝ) : EReal)) = ((q⁻¹ : ℝ) : EReal) := by
    rw [← EReal.coe_mul]
    congr 1
    field_simp
  calc
    _ ≤ ((p⁻¹ : ℝ) : EReal) * (((p / q : ℝ) : EReal) * upperLogRate (S q)) :=
      mul_le_mul_of_nonneg_left hs (by exact_mod_cast (inv_pos.mpr hp0).le)
    _ = _ := by rw [← mul_assoc, heq]

/-- Pointwise Hölder makes the upper logarithmic rate convex when it is finite. -/
theorem qmix_convex_upperLogRate {a b : ℝ} {S : ℝ → ℕ → ℝ≥0∞}
    (hfin : ∀ p ∈ Icc a b, upperLogRate (S p) ≠ ⊤ ∧ upperLogRate (S p) ≠ ⊥)
    (hholder : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, ∀ t : ℝ, 0 < t → t < 1 → ∀ k,
      S (t * p + (1 - t) * q) k ≤ S p k ^ t * S q k ^ (1 - t)) :
    ConvexOn ℝ (Icc a b) (fun p ↦ (upperLogRate (S p)).toReal) := by
  let A (p : ℝ) := (upperLogRate (S p)).toReal
  have hA (p : ℝ) (hp : p ∈ Icc a b) : (A p : EReal) = upperLogRate (S p) :=
    EReal.coe_toReal (hfin p hp).1 (hfin p hp).2
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq t u ht hu htu
  change A (t * p + u * q) ≤ t * A p + u * A q
  rcases ht.eq_or_lt with rfl | ht'
  · have : u = 1 := by linarith
    simp [this]
  rcases hu.eq_or_lt with rfl | hu'
  · have : t = 1 := by linarith
    simp [this]
  have hu'₀ : u = 1 - t := by linarith
  have hz : t * p + u * q ∈ Icc a b := (convex_Icc a b) hp hq ht hu htu
  refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 ?_
  rw [hA _ hz]
  apply qmix_upperLogRate_le_of_exp
  have hp' : upperLogRate (S p) < ((A p + ε : ℝ) : EReal) := (hA _ hp) ▸
    EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  have hq' : upperLogRate (S q) < ((A q + ε : ℝ) : EReal) := (hA _ hq) ▸
    EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  filter_upwards [qmix_eventually_le_exp hp', qmix_eventually_le_exp hq'] with k hpk hqk
  have hh := hholder p hp q hq t ht' (by linarith) k
  rw [← hu'₀] at hh
  refine hh.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hpk ht) (ENNReal.rpow_le_rpow hqk hu)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hu,
    ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  linear_combination ε * (((k : ℝ) + 2) * Real.log 3) * htu

/-- Two upper rates with the same power-mean order, one continuous after normalization, coincide
at interior orders if they coincide at the rational orders. -/
theorem qmix_rate_eq_of_rat {a b : ℝ} {A : ℝ → ℝ} {B : ℝ → EReal}
    (hA : ContinuousOn A (Ioo a b)) (hB : MonotoneOn B (Icc a b))
    (hrat : ∀ r : ℚ, (r : ℝ) ∈ Icc a b → B r = (A r : EReal))
    {p : ℝ} (hp : p ∈ Ioo a b) : B p = (A p : EReal) := by
  have hAc : ContinuousAt (fun r ↦ (A r : EReal)) p :=
    continuous_coe_real_ereal.continuousAt.comp
      ((hA p hp).continuousAt (Ioo_mem_nhds hp.1 hp.2))
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hAc (gt_mem_nhds h))
    obtain ⟨q, hpq, hq⟩ := exists_rat_btwn (lt_min hp.2 (lt_add_of_pos_right p hε))
    have hqc : (q : ℝ) ∈ Icc a b := ⟨hp.1.le.trans hpq.le, (hq.trans_le (min_le_left _ _)).le⟩
    have hqb : (q : ℝ) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hpq)]
      linarith only [hq.trans_le (min_le_right _ _)]
    exact (not_lt_of_ge ((hrat q hqc) ▸ hB ⟨hp.1.le, hp.2.le⟩ hqc hpq.le)) (hsub hqb)
  · by_contra! h
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hAc (lt_mem_nhds h))
    obtain ⟨q, hq, hqp⟩ := exists_rat_btwn (max_lt hp.1 (sub_lt_self _ hε))
    have hqc : (q : ℝ) ∈ Icc a b := ⟨((le_max_left _ _).trans hq.le), hqp.le.trans hp.2.le⟩
    have hqb : (q : ℝ) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hqp)]
      linarith only [(le_max_right _ _).trans_lt hq]
    exact (not_lt_of_ge ((hrat q hqc) ▸ hB hqc ⟨hp.1.le, hp.2.le⟩ hqp.le)) (hsub hqb)

end QuenchedIntermittency
