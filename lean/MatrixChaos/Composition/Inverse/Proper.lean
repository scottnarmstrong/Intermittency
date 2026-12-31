module

public import MatrixChaos.Composition.Inverse.Sup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MatrixChaos.Composition.Forward.TimeMoments
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Properness from displacement moments

A bounded moment of the displacement is interpolated with its spatial increment estimate.
The resulting spatial exponent is below the moment exponent, so the probabilities of large
displacements on dyadically expanding balls are summable.
-/

public section

open MeasureTheory Filter Set Bornology
open scoped ENNReal NNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compFlow_norm_lower_on_shells {d : ℕ} {f : E d → E d}
    (hf : Continuous f) (N : ℕ)
    (h : ∀ n ≥ N, ∀ x : E d, ‖x‖ < 4 * (2 : ℝ) ^ n → ‖f x - x‖ < 2 ^ n) :
    IsProperMap f := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hf, ?_⟩
  rw [← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  have hnorm := tendsto_norm_cobounded_atTop (E := E d)
  have he : ∀ᶠ x in cobounded (E d), ‖x‖ / 2 ≤ ‖f x‖ := by
    filter_upwards [hnorm.eventually_ge_atTop (2 * 2 ^ N)] with x hx
    have hex : ∃ n : ℕ, ‖x‖ < 4 * (2 : ℝ) ^ n := by
      exact ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually_gt_atTop
        (‖x‖ / 4)).exists.imp fun n hn => by linarith
    let n := Nat.find hex
    have hn : ‖x‖ < 4 * (2 : ℝ) ^ n := Nat.find_spec hex
    have hN : N ≤ n := by
      by_contra! hlt
      have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show n + 1 ≤ N by omega)
      rw [pow_succ] at hpow
      linarith
    have hsmall : 2 * (2 : ℝ) ^ n ≤ ‖x‖ := by
      cases hn0 : n with
      | zero => simpa only [hn0, pow_zero] using
          (mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)) zero_le_two).trans hx
      | succ m =>
        have hm : ¬ ‖x‖ < 4 * (2 : ℝ) ^ m :=
          Nat.find_min hex (show m < n by omega)
        rw [pow_succ]
        linarith
    have hsub := norm_sub_norm_le x (f x)
    rw [norm_sub_rev] at hsub
    linarith only [hsub, h n hN x hn, hsmall]
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [he, hnorm.eventually_ge_atTop (2 * A)] with x hx hx'
  linarith

/-- Uniform displacement moments and the spatial increment estimate imply that almost every
sample map is proper. -/
theorem compFlow_ae_isProperMap {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x, Measurable fun ω => F ω x) (hc : ∀ ω, Continuous (F ω))
    (hdisp : ∀ x, ∫⁻ ω, ‖F ω x - x‖ₑ ^ (d + 2) ∂P ≤ ENNReal.ofReal C)
    (hspace : ∀ x y, ∫⁻ ω, ‖F ω x - F ω y‖ₑ ^ (d + 2) ∂P ≤
      ENNReal.ofReal (C * ‖x - y‖ ^ (d + 2))) :
    ∀ᵐ ω ∂P, IsProperMap (F ω) := by
  let p := d + 2
  let b := d + 1
  let A (x : E d) (ω : Ω) := F ω x - x
  have hmA (x : E d) : Measurable (A x) := (hm x).sub measurable_const
  have hcA (ω : Ω) : Continuous (fun x => A x ω) := (hc ω).sub continuous_id
  have hp : 1 ≤ p := by dsimp [p]; omega
  have htwo : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
    simp [ENNReal.ofReal_pow]
  let K := (2 : ℝ) ^ (p - 1) * (2 * C + 1)
  have hK : 0 ≤ K := by positivity
  have hK' : ∀ x y : E d, (∫⁻ ω, ‖A x ω - A y ω‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (K * ‖x - y‖ ^ b) := by
    intro x y
    by_cases hxy : ‖x - y‖ ≤ 1
    · have h := forward_lintegral_add_pow_le (P := P)
        (f := fun ω => F ω x - F ω y) (g := fun _ => y - x) ((hm x).sub (hm y)).enorm.aemeasurable
        (measurable_const (a := ‖y - x‖ₑ)).aemeasurable hp
      have he (ω : Ω) : (F ω x - F ω y) + (y - x) = A x ω - A y ω := by
        dsimp [A]
        abel
      simp only [he, lintegral_const, measure_univ, mul_one, enorm_sub_rev y x] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hspace x y) le_rfl) zero_le).trans ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity)
        (by positivity), htwo, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← add_one_mul]
      have hpow : ‖x - y‖ ^ p ≤ ‖x - y‖ ^ b :=
        pow_le_pow_of_le_one (norm_nonneg _) hxy (by dsimp [p, b]; omega)
      change (2 : ℝ) ^ (p - 1) * ((C + 1) * ‖x - y‖ ^ p) ≤
        ((2 : ℝ) ^ (p - 1) * (2 * C + 1)) * ‖x - y‖ ^ b
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (show C + 1 ≤ 2 * C + 1 by linarith) hpow
          (pow_nonneg (norm_nonneg _) _) (by positivity)) (by positivity)
    · have h := forward_lintegral_add_pow_le (P := P) (f := A x) (g := fun ω => -A y ω) (hmA x).enorm.aemeasurable
        ((hmA y).neg.enorm.aemeasurable) hp
      simp only [← sub_eq_add_neg, enorm_neg] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hdisp x) (hdisp y)) zero_le).trans ?_)
      rw [← ENNReal.ofReal_add hC hC, htwo, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow : 1 ≤ ‖x - y‖ ^ b := one_le_pow₀ (le_of_not_ge hxy)
      dsimp [K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hC, hpow, mul_nonneg hC (sub_nonneg.mpr hpow)])
        (by positivity)
  obtain ⟨L, hL, hsup⟩ := compFlow_lintegral_sup_pow_le (d := d) (G := E d)
    hp (Nat.lt_succ_self d)
  let r (n : ℕ) : ℝ := 4 * 2 ^ n
  let U (n : ℕ) (ω : Ω) := ⨆ x : Metric.ball (0 : E d) (r n), ‖A x ω‖ₑ ^ p
  let S (n : ℕ) := {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) ≤ U n ω}
  have hU (n : ℕ) : Measurable (U n) :=
    compFlow_measurable_iSup (fun x => (hmA x).enorm.pow_const p)
      (fun ω => (ENNReal.continuous_pow p).comp (((hcA ω).comp continuous_subtype_val).enorm))
  let M := L * (C + K * 4 ^ b)
  have hM : 0 ≤ M := by positivity
  have hmoment (n : ℕ) : (∫⁻ ω, U n ω ∂P) ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ n) ^ b) := by
    have hr : 0 < r n := by dsimp [r]; positivity
    refine (hsup P A 0 hr hK hC hmA hcA (hdisp 0) fun x y _ _ => hK' x y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change L * (C + K * (4 * (2 : ℝ) ^ n) ^ b) ≤ (L * (C + K * 4 ^ b)) * ((2 : ℝ) ^ n) ^ b
    rw [mul_pow, ← mul_assoc K, mul_assoc L, add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right hC (one_le_pow₀ (one_le_pow₀ (by norm_num)))) le_rfl) hL
  have htail (n : ℕ) : P (S n) ≤ ENNReal.ofReal M * (2⁻¹ : ℝ≥0∞) ^ n := by
    have hn : (0 : ℝ) < 2 ^ n := by positivity
    have hden : 0 < ((2 : ℝ) ^ n) ^ p := pow_pos hn _
    have hmark := meas_ge_le_lintegral_div (μ := P) (hU n).aemeasurable
      (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top
    calc
      P (S n) ≤ (∫⁻ ω, U n ω ∂P) / ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) := hmark
      _ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ n) ^ b) /
          ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) := by gcongr; exact hmoment n
      _ = ENNReal.ofReal M * (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [← ENNReal.ofReal_div_of_pos hden]
        have he : p = b + 1 := rfl
        rw [he, pow_succ ((2 : ℝ) ^ n) b]
        have hr : M * ((2 : ℝ) ^ n) ^ b / (((2 : ℝ) ^ n) ^ b * (2 : ℝ) ^ n) =
            M * ((2 : ℝ)⁻¹) ^ n := by
          rw [inv_pow]
          field_simp
        rw [hr, ENNReal.ofReal_mul hM, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hsum : (∑' n, P (S n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine compFlow_norm_lower_on_shells (hc ω) N fun n hn x hx => ?_
  have hpoint : ‖A x ω‖ₑ ^ p ≤ U n ω :=
    le_iSup (fun y : Metric.ball (0 : E d) (r n) => ‖A y ω‖ₑ ^ p)
      ⟨x, by simpa only [Metric.mem_ball, dist_zero_right, r] using hx⟩
  by_contra! hge
  apply hN n hn
  change ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) ≤ U n ω
  rw [ENNReal.ofReal_pow (by positivity)]
  have he : ENNReal.ofReal ((2 : ℝ) ^ n) ≤ ‖A x ω‖ₑ :=
    (ENNReal.ofReal_le_ofReal hge).trans_eq (ofReal_norm (A x ω))
  exact (pow_le_pow_left' he _).trans hpoint

end MatrixChaos
