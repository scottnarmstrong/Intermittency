module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Almost-sure exponential bounds from moment estimates -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnomalousScaling.Proof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem main_ae_eventual_exponential (X : ℤ → Ω → ℝ≥0∞) (n : ℤ)
    {K L a t : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (ha : 0 ≤ a) (ht : a < t)
    (hX : ∀ m : ℤ, n + 2 ≤ m → Measurable (X m))
    (hmean : ∀ m : ℤ, n + 2 ≤ m → (∫⁻ ω, X m ω ∂μ) ≤
      ENNReal.ofReal (K * Real.exp (L * a * ((m : ℝ) - (n + 2))))) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℤ in atTop, X m ω ≤
      ENNReal.ofReal (Real.exp (L * t * ((m : ℝ) - n))) := by
  let F (k : ℕ) := n + 2 + (k : ℤ)
  let B (k : ℕ) := ENNReal.ofReal (Real.exp (L * t * ((k : ℝ) + 2)))
  let E (k : ℕ) := {ω | B k ≤ X (F k) ω}
  let r := Real.exp (L * (a - t))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hL (sub_neg.mpr ht))
  have hmass (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (K * r ^ k) := by
    have hFk : n + 2 ≤ F k := by dsimp [F]; omega
    have hdepth : ((F k : ℤ) : ℝ) - ((n : ℝ) + 2) = k := by
      push_cast [F]
      ring
    have hB : 0 < Real.exp (L * t * ((k : ℝ) + 2)) := Real.exp_pos _
    calc
      _ ≤ (∫⁻ ω, X (F k) ω ∂μ) / B k :=
        meas_ge_le_lintegral_div (hX _ hFk).aemeasurable (ENNReal.ofReal_pos.mpr hB).ne'
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (K * Real.exp (L * a * (k : ℝ))) / B k := by
        exact ENNReal.div_le_div (by simpa only [hdepth] using hmean _ hFk) le_rfl
      _ = ENNReal.ofReal (K * Real.exp (L * a * (k : ℝ) - L * t * ((k : ℝ) + 2))) := by
        dsimp only [B]
        rw [← ENNReal.ofReal_div_of_pos hB, mul_div_assoc, ← Real.exp_sub]
      _ ≤ _ := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
        have hLt : 0 ≤ L * t := mul_nonneg hL.le (ha.trans ht.le)
        nlinarith only [hLt]
  have hfinite : (∑' k, μ (E k)) ≠ ⊤ := by
    have hgeometric : Summable (fun k : ℕ ↦ r ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hr
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hmass)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [r]; positivity)
      (hgeometric.mul_left K)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  obtain ⟨k, hk⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨F k, fun m hm ↦ ?_⟩
  let j := (m - (n + 2)).toNat
  have hj : (j : ℤ) = m - (n + 2) := Int.toNat_of_nonneg (by dsimp [F] at hm; omega)
  have hkj : k ≤ j := by dsimp [F] at hm; omega
  have hjm : F j = m := by dsimp [F]; rw [hj]; ring
  have hdepth : (j : ℝ) + 2 = (m : ℝ) - n := by
    have h : (j : ℝ) = (m : ℝ) - ((n : ℝ) + 2) := by exact_mod_cast hj
    linarith only [h]
  have hgood : X (F j) ω < B j := lt_of_not_ge (hk j hkj)
  simpa only [hjm, B, hdepth] using hgood.le

private theorem main_limsup_of_exponentials (X : ℤ → ℝ≥0∞) (n : ℤ) {L a : ℝ}
    (hL : 0 < L)
    (hX : ∀ t : ℚ, a < t → ∀ᶠ m : ℤ in atTop,
      X m ≤ ENNReal.ofReal (Real.exp (L * (t : ℝ) * ((m : ℝ) - n)))) :
    limsup (fun m : ℤ ↦ ENNReal.log (X m) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤ (a : EReal) := by
  by_contra! h
  obtain ⟨t, ht, htr⟩ := EReal.exists_rat_btwn_of_lt h
  apply htr.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hX t (EReal.coe_lt_coe_iff.mp ht), eventually_ge_atTop (n + 1)] with m hXm hm
  have hD : 0 < L * ((m : ℝ) - n) := mul_pos hL (sub_pos.mpr (by exact_mod_cast (show n < m by omega)))
  apply (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hD) (EReal.coe_ne_top _)).mpr
  rw [← EReal.coe_mul]
  have hlog := ENNReal.log_monotone hXm
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  convert hlog using 2
  ring

private theorem main_eventual_exp_of_comparison (X Y : ℤ → ℝ≥0∞) (n : ℤ)
    {L s t : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hst : s < t)
    (hY : ∀ᶠ m : ℤ in atTop, Y m ≤ ENNReal.ofReal (Real.exp (L * s * ((m : ℝ) - n))))
    (hXY : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, n + 2 ≤ m → X m ≤ ENNReal.ofReal K * (1 + Y m)) :
    ∀ᶠ m : ℤ in atTop, X m ≤ ENNReal.ofReal (Real.exp (L * t * ((m : ℝ) - n))) := by
  obtain ⟨K, hK, hXY⟩ := hXY
  let D := L * (t - s)
  have hD : 0 < D := mul_pos hL (sub_pos.mpr hst)
  obtain ⟨z, hz⟩ := exists_int_gt (Real.log (max 1 (2 * K)) / D + n)
  filter_upwards [hY, eventually_ge_atTop z, eventually_ge_atTop (n + 2)] with m hym hmz hm
  have hzm : (z : ℝ) ≤ m := by exact_mod_cast hmz
  have hdepth : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ m by omega))
  have he : 1 ≤ Real.exp (L * s * ((m : ℝ) - n)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hL.le hs) hdepth)
  have hsmall : 2 * K ≤ Real.exp (D * ((m : ℝ) - n)) := by
    have h₁ : Real.log (max 1 (2 * K)) / D ≤ (m : ℝ) - n := by linarith only [hz, hzm]
    have h₂ := Real.exp_le_exp.mpr ((div_le_iff₀ hD).mp h₁)
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _)), mul_comm ((m : ℝ) - n) D] at h₂
    exact (le_max_right _ _).trans h₂
  calc
    _ ≤ ENNReal.ofReal K * (1 + Y m) := hXY _ hm
    _ ≤ ENNReal.ofReal K * (1 + ENNReal.ofReal (Real.exp (L * s * ((m : ℝ) - n)))) := by gcongr
    _ = ENNReal.ofReal (K * (1 + Real.exp (L * s * ((m : ℝ) - n)))) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hK]
    _ ≤ ENNReal.ofReal (2 * K * Real.exp (L * s * ((m : ℝ) - n))) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_left he hK]
    _ ≤ ENNReal.ofReal (Real.exp (L * t * ((m : ℝ) - n))) := by
      rw [show L * t * ((m : ℝ) - n) = D * ((m : ℝ) - n) + L * s * ((m : ℝ) - n) by
        dsimp [D]; ring, Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le)

/-- Countable intersections of the Borel–Cantelli bounds give the stated limsup
simultaneously for all moment orders, using right approximation by rational orders. -/
theorem main_ae_limsup_moments (X : ℤ → ℝ → ℤ → Ω → ℝ≥0∞)
    (admissible : ℤ → Prop) (P L : ℝ) (hL : 0 < L) (a : ℝ → ℝ) (ha : Continuous a)
    (ha₀ : ∀ p : ℝ, 2 ≤ p → 0 ≤ a p)
    (hmeas : ∀ n p m, admissible n → 2 ≤ p → p ≤ P → n + 2 ≤ m → Measurable (X n p m))
    (hmean : ∀ n p, admissible n → 2 ≤ p → p ≤ P → ∃ K : ℝ, 0 ≤ K ∧
      ∀ m : ℤ, n + 2 ≤ m → (∫⁻ ω, X n p m ω ∂μ) ≤
        ENNReal.ofReal (K * Real.exp (L * a p * ((m : ℝ) - (n + 2)))))
    (hcompare : ∀ n p q, admissible n → 2 ≤ p → p ≤ q → q ≤ P → ∀ ω, ∃ K : ℝ, 0 ≤ K ∧
      ∀ m : ℤ, n + 2 ≤ m → X n p m ω ≤ ENNReal.ofReal K * (1 + X n q m ω)) :
    ∀ᵐ ω ∂μ, ∀ p : ℝ, 2 ≤ p → p ≤ P → ∀ n : ℤ, admissible n →
      limsup (fun m : ℤ ↦ ENNReal.log (X n p m ω) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤
        (a p : EReal) := by
  let E (n : ℤ) (p : ℝ) (t : ℚ) (ω : Ω) : Prop :=
    admissible n → 2 ≤ p → p ≤ P → a p < t → ∀ᶠ m : ℤ in atTop,
      X n p m ω ≤ ENNReal.ofReal (Real.exp (L * (t : ℝ) * ((m : ℝ) - n)))
  have hfixed (n : ℤ) (p : ℝ) (t : ℚ) : ∀ᵐ ω ∂μ, E n p t ω := by
    classical
    by_cases h : admissible n ∧ 2 ≤ p ∧ p ≤ P ∧ a p < t
    · obtain ⟨hn, hp, hpP, ht⟩ := h
      obtain ⟨K, hK, hbound⟩ := hmean n p hn hp hpP
      filter_upwards [main_ae_eventual_exponential (X n p) n hK hL (ha₀ p hp) ht
        (fun m ↦ hmeas n p m hn hp hpP) hbound] with ω hω
      exact fun _ _ _ _ ↦ hω
    · exact ae_of_all _ fun ω hn hp hpP ht ↦ False.elim (h ⟨hn, hp, hpP, ht⟩)
  have hrat : ∀ᵐ ω ∂μ, ∀ (n : ℤ) (p t : ℚ), E n p t ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun p ↦ ae_all_iff.2 fun t ↦ hfixed n p t
  have hend : ∀ᵐ ω ∂μ, ∀ (n : ℤ) (t : ℚ), E n P t ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun t ↦ hfixed n P t
  filter_upwards [hrat, hend] with ω hr he p hp hpP n hn
  apply main_limsup_of_exponentials _ _ hL
  intro t ht
  rcases hpP.eq_or_lt with rfl | hpP
  · exact he n t hn hp le_rfl ht
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousAt_iff.1 (ha.continuousAt (x := p)) (t - a p)
    (sub_pos.mpr ht)
  obtain ⟨q, hpq, hq⟩ := exists_rat_btwn (show p < min P (p + δ) by
    exact lt_min hpP (lt_add_of_pos_right _ hδ))
  have hqP : (q : ℝ) ≤ P := hq.le.trans (min_le_left _ _)
  have hqa : a (q : ℝ) < t := by
    have hd : dist (q : ℝ) p < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpq.le)]
      linarith only [hq.trans_le (min_le_right _ _)]
    have H := hloc hd
    rw [Real.dist_eq] at H
    linarith only [(abs_lt.mp H).2]
  obtain ⟨s, hs, hst⟩ := exists_rat_btwn hqa
  exact main_eventual_exp_of_comparison (X n p · ω) (X n q · ω) n hL
    ((ha₀ q (hp.trans hpq.le)).trans hs.le) hst (hr n q s hn (hp.trans hpq.le) hqP hs)
    (hcompare n p q hn hp hpq.le hqP ω)

end AnomalousScaling.Proof
