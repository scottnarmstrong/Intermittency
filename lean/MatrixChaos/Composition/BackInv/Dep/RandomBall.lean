module

public import MatrixChaos.Composition.Inverse.Sup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A field on a random ball

A real random field `A y` on `ℝ^d`, continuous in `y`, with uniform `L^{2p}` moments at `0` and
Hölder-`1` increments in `L^{2p}` (`d < 2p`), is dominated on every ball of random radius `R` by a
measurable `H` with `E H ≤ C (1 + L + M + E R^{4p})`: the weighted supremum
`T = sup_y (|A y|^p (1 + |y|)^{-2p})²` is controlled by the dyadic balls and
`compFlow_lintegral_sup_pow_le`, and `a ≤ x² + ν²` for `a = x ν` removes the dependence between `A`
and `R` without Hölder or Markov.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MatrixChaos

private theorem randomBall_real_le {p : ℕ} {a r ρ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrρ : r ≤ ρ) :
    a ^ p ≤ (a ^ p / (1 + r) ^ (2 * p)) ^ 2 + (1 + ρ) ^ (4 * p) := by
  have h1 : 0 < (1 + r) ^ (2 * p) := by positivity
  have hν : (1 + r) ^ (2 * p) ≤ (1 + ρ) ^ (2 * p) := pow_le_pow_left₀ (by linarith) (by linarith) _
  set x := a ^ p / (1 + r) ^ (2 * p) with hx
  have hx0 : 0 ≤ x := by positivity
  have e1 : a ^ p = x * (1 + r) ^ (2 * p) := by rw [hx]; field_simp
  have e2 : (1 + ρ) ^ (4 * p) = ((1 + ρ) ^ (2 * p)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e2, e1]
  nlinarith [sq_nonneg (x - (1 + ρ) ^ (2 * p)), mul_le_mul_of_nonneg_left hν hx0,
    sq_nonneg ((1 + ρ) ^ (2 * p))]

private theorem randomBall_real_dyadic {p : ℕ} {a r : ℝ} (hr : 0 ≤ r) {t : ℝ}
    (ht : 0 < t) (htr : t ≤ 2 * (1 + r)) :
    (a ^ p / (1 + r) ^ (2 * p)) ^ 2 ≤ a ^ (2 * p) * (2 ^ (4 * p) * (t ^ (4 * p))⁻¹) := by
  have h1 : 0 < (1 + r) := by linarith
  have h : ((1 + r) ^ (4 * p))⁻¹ ≤ 2 ^ (4 * p) * (t ^ (4 * p))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos ht _), inv_mul_le_iff₀ (pow_pos h1 _)]
    have := pow_le_pow_left₀ ht.le htr (4 * p)
    rw [mul_pow] at this
    linarith
  calc _ = a ^ (2 * p) * ((1 + r) ^ (4 * p))⁻¹ := by
        rw [div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Even.pow_nonneg ⟨p, by ring⟩ a)

/-- **A measurable majorant of a field on a random ball.** If `d < 2 p`, `E |A 0|^{2p} ≤ L`,
`E |A y - A z|^{2p} ≤ M |y - z|^{2p}` and `E |R|^{4p} ≤ K`, then `sup_{|y| ≤ R} |A y|^p ≤ H` for a
measurable `H` with `E H ≤ C (1 + L + M + K)`, `C` depending only on `d` and `p`. -/
theorem exists_measurable_majorant_randomBall {d p : ℕ} (hp : 1 ≤ p) (hd : d < 2 * p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (R : Ω → ℝ) {L M K : ℝ}, 0 ≤ L → 0 ≤ M → 0 ≤ K →
      (∀ y, Measurable (A y)) → (∀ ω, Continuous fun y => A y ω) → Measurable R →
      (∫⁻ ω, ‖A 0 ω‖ₑ ^ (2 * p) ∂P) ≤ ENNReal.ofReal L →
      (∀ y z, ∫⁻ ω, ‖A y ω - A z ω‖ₑ ^ (2 * p) ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ (2 * p))) →
      (∫⁻ ω, ‖R ω‖ₑ ^ (4 * p) ∂P) ≤ ENNReal.ofReal K →
      ∃ H : Ω → ℝ≥0∞, Measurable H ∧
        (∀ ω, ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω), ‖A y ω‖ₑ ^ p ≤ H ω) ∧
        ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (C * (1 + L + M + K)) := by
  obtain ⟨C₀, hC₀, hsup⟩ := compFlow_lintegral_sup_pow_le (d := d) (G := ℝ) (p := 2 * p)
    (b := 2 * p) (by omega) hd
  refine ⟨2 ^ (4 * p) * (2 * C₀ + 1), by positivity, fun {Ω} _ P _ A R L M K hL hM hK0 hm hc hR h0 hinc hK => ?_⟩
  let V (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ n),
    ‖A y ω‖ₑ ^ (2 * p)
  let T (ω : Ω) : ℝ≥0∞ := ⨆ y : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal ((‖A y ω‖ ^ p / (1 + ‖y‖) ^ (2 * p)) ^ 2)
  have hV (n : ℕ) : Measurable (V n) :=
    compFlow_measurable_iSup (fun y => (hm y).enorm.pow_const _)
      (fun ω => (ENNReal.continuous_pow _).comp (((hc ω).comp continuous_subtype_val).enorm))
  have hT : Measurable T := by
    refine compFlow_measurable_iSup (fun y => ?_) (fun ω => ?_)
    · exact ENNReal.measurable_ofReal.comp ((((hm y).norm.pow_const p).div_const _).pow_const 2)
    · refine ENNReal.continuous_ofReal.comp (Continuous.pow (Continuous.div ((hc ω).norm.pow p)
        (by fun_prop) fun y => by positivity) 2)
  have hVint (n : ℕ) : (∫⁻ ω, V n ω ∂P) ≤ ENNReal.ofReal (C₀ * (L + M * ((2 : ℝ) ^ n) ^ (2 * p))) :=
    hsup P A 0 (r := (2 : ℝ) ^ n) (by positivity) hM hL hm hc h0 fun y z _ _ => hinc y z
  have hdy (y : EuclideanSpace ℝ (Fin d)) :
      ∃ n : ℕ, ‖y‖ < 2 ^ n ∧ (2 : ℝ) ^ n ≤ 2 * (1 + ‖y‖) := by
    have hex : ∃ n : ℕ, ‖y‖ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt _ (by norm_num)
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hn : Nat.find hex with
    | zero => simp; linarith [norm_nonneg y]
    | succ m =>
      have := Nat.find_min hex (show m < Nat.find hex by omega)
      rw [pow_succ]
      linarith [not_lt.1 this]
  -- the weighted supremum is controlled by the dyadic balls
  have hTle (ω : Ω) : T ω ≤ ∑' n : ℕ, V n ω * ENNReal.ofReal (2 ^ (4 * p) * (((2 : ℝ) ^ n) ^ (4 * p))⁻¹) := by
    refine iSup_le fun y => ?_
    obtain ⟨n, hn1, hn2⟩ := hdy y
    refine le_trans ?_ (ENNReal.le_tsum n)
    refine (ENNReal.ofReal_le_ofReal (randomBall_real_dyadic (p := p) (a := ‖A y ω‖)
      (norm_nonneg y) (by positivity) hn2)).trans ?_
    rw [ENNReal.ofReal_mul (Even.pow_nonneg ⟨p, by ring⟩ _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    gcongr
    exact le_iSup (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ n) =>
      ‖A z ω‖ₑ ^ (2 * p)) ⟨y, by simpa using hn1⟩
  have hpt (ω : Ω) : ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω), ‖A y ω‖ₑ ^ p ≤
      T ω + ENNReal.ofReal ((1 + ‖R ω‖) ^ (4 * p)) := by
    refine iSup_le fun ⟨y, hy⟩ => ?_
    have hy' : ‖y‖ ≤ ‖R ω‖ := by
      simpa using hy.trans (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (randomBall_real_le (p := p) (norm_nonneg (A y ω))
      (norm_nonneg y) hy')).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_left (le_iSup (fun z : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal ((‖A z ω‖ ^ p / (1 + ‖z‖) ^ (2 * p)) ^ 2)) y) _
  refine ⟨fun ω => T ω + ENNReal.ofReal ((1 + ‖R ω‖) ^ (4 * p)), ?_, hpt, ?_⟩
  · exact hT.add (ENNReal.measurable_ofReal.comp ((measurable_const.add hR.norm).pow_const _))
  -- the integral of `T`
  set C₁ : ℝ := 2 ^ (4 * p) * C₀ * (L + M) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by positivity) hC₀) (add_nonneg hL hM)
  have hterm (n : ℕ) : (∫⁻ ω, V n ω * ENNReal.ofReal (2 ^ (4 * p) * (((2 : ℝ) ^ n) ^ (4 * p))⁻¹) ∂P) ≤
      ENNReal.ofReal C₁ * (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [lintegral_mul_const _ (hV n)]
    have hinv : (2⁻¹ : ℝ≥0∞) ^ n = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    have ht : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hu : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ (2 * p) := le_self_pow₀ ht (by omega)
    set t : ℝ := (2 : ℝ) ^ n
    set u : ℝ := t ^ (2 * p)
    have hu1 : 1 ≤ u := ht.trans hu
    have hLM : L + M * u ≤ (L + M) * u := by nlinarith
    have h4 : t ^ (4 * p) = u * u := by simp only [u]; rw [← pow_add]; ring_nf
    refine (mul_le_mul_left (hVint n) _).trans ?_
    rw [hinv, mul_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu0 : 0 < u := by linarith
    calc _ ≤ 2 ^ (4 * p) * (u * u)⁻¹ * (C₀ * ((L + M) * u)) := by
          rw [h4]; gcongr
      _ = C₁ * u⁻¹ := by rw [hC₁]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hu) hC₁0
  have hTint : (∫⁻ ω, T ω ∂P) ≤ ENNReal.ofReal (2 * C₁) := by
    calc _ ≤ ∫⁻ ω, ∑' n : ℕ, V n ω * ENNReal.ofReal (2 ^ (4 * p) * (((2 : ℝ) ^ n) ^ (4 * p))⁻¹) ∂P :=
          lintegral_mono hTle
      _ = ∑' n : ℕ, ∫⁻ ω, V n ω * ENNReal.ofReal (2 ^ (4 * p) * (((2 : ℝ) ^ n) ^ (4 * p))⁻¹) ∂P :=
          lintegral_tsum fun n => ((hV n).mul_const _).aemeasurable
      _ ≤ ∑' n : ℕ, ENNReal.ofReal C₁ * (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * C₁) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
          ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  have hpow (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ (4 * p) ≤ 2 ^ (4 * p) * (1 + x ^ (4 * p)) := by
    rcases le_total x 1 with h | h
    · calc _ ≤ (2 : ℝ) ^ (4 * p) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx (4 * p)])
    · calc _ ≤ (2 * x) ^ (4 * p) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = 2 ^ (4 * p) * x ^ (4 * p) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRint : (∫⁻ ω, ENNReal.ofReal ((1 + ‖R ω‖) ^ (4 * p)) ∂P) ≤
      ENNReal.ofReal (2 ^ (4 * p) * (1 + K)) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (4 * p)) * (1 + ‖R ω‖ₑ ^ (4 * p)) ∂P := by
          refine lintegral_mono fun ω => ?_
          refine (ENNReal.ofReal_le_ofReal (hpow _ (norm_nonneg _))).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
            (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = ENNReal.ofReal (2 ^ (4 * p)) * (1 + ∫⁻ ω, ‖R ω‖ₑ ^ (4 * p) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (2 ^ (4 * p)) * (1 + ENNReal.ofReal K) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hK0,
            ← ENNReal.ofReal_mul (by positivity)]
  calc _ = (∫⁻ ω, T ω ∂P) + ∫⁻ ω, ENNReal.ofReal ((1 + ‖R ω‖) ^ (4 * p)) ∂P :=
        lintegral_add_left hT _
    _ ≤ ENNReal.ofReal (2 * C₁) + ENNReal.ofReal (2 ^ (4 * p) * (1 + K)) := add_le_add hTint hRint
    _ = ENNReal.ofReal (2 * C₁ + 2 ^ (4 * p) * (1 + K)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hC₁]
        have h2 : (0 : ℝ) ≤ 2 ^ (4 * p) := by positivity
        nlinarith [mul_nonneg h2 hC₀, mul_nonneg h2 hL, mul_nonneg h2 hM, mul_nonneg h2 hK0,
          mul_nonneg (mul_nonneg h2 hC₀) hL, mul_nonneg (mul_nonneg h2 hC₀) hM,
          mul_nonneg (mul_nonneg h2 hC₀) hK0]

end MatrixChaos
