module

public import IntermittentField.Signed.Pairing.Geometry
public import IntermittentField.Signed.Pairing.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The energy of a box indicator is finite below order `1/2`

`sections/07-inviscid.tex:183`. For the box `A` and `0 < s < 1/2` the Gagliardo energy of `𝟙_A` is finite: the
translation integral is `≲ min(1, ‖h‖)` and `‖h‖^{1-d-2s}` is integrable at `0`.
-/

public section

namespace IntermittentField

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem sgpair_pow_sub_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ (m + 1) - a ^ (m + 1) ≤ (m + 1) * (b - a) * b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) ≤ b ^ (m + 1) := pow_le_pow_left₀ ha hab _
    have h2 : b ^ (m + 1 + 1) - a ^ (m + 1 + 1) = b * (b ^ (m + 1) - a ^ (m + 1)) +
        (b - a) * a ^ (m + 1) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left ih (ha.trans hab)
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    have h5 : ((m : ℝ) + 1 + 1) * (b - a) * b ^ (m + 1) =
        b * (((m : ℝ) + 1) * (b - a) * b ^ m) + (b - a) * b ^ (m + 1) := by ring
    push_cast
    rw [h5]
    exact add_le_add h3 h4

/-- Small translations of a box indicator (`d = m + 1`): `∫ |𝟙_A(x+h) - 𝟙_A(x)|² ≤ K ‖h‖` for `‖h‖ ≤ 1`. -/
theorem sgpair_translate_small (m : ℕ) (c : Fin (m + 1) → ℝ) {r : ℝ} (hr : 0 < r)
    (h : EuclideanSpace ℝ (Fin (m + 1))) (hh : ‖h‖ ≤ 1) :
    ∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * (m + 1) * (2 * r + 2) ^ m * ‖h‖) := by
  refine (sgpair_translate_le c hr h).trans ?_
  have hρ := norm_nonneg h
  have e : volume (sgpairBox c (r + ‖h‖)) - volume (sgpairBox c r) =
      ENNReal.ofReal ((2 * (r + ‖h‖)) ^ (m + 1) - (2 * r) ^ (m + 1)) := by
    rw [sgpair_volume_box c hr, sgpair_volume_box c (by positivity), ENNReal.ofReal_sub _ (by positivity)]
  have e2 : ∀ D : ℝ, 2 * ENNReal.ofReal D = ENNReal.ofReal (2 * D) := fun D ↦ by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [e, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sgpair_pow_sub_le m (a := 2 * r) (b := 2 * (r + ‖h‖)) (by positivity) (by linarith)
  have h2 : (2 * (r + ‖h‖)) ^ m ≤ (2 * r + 2) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (m + 1 : ℝ) * (2 * (r + ‖h‖) - 2 * r) * (2 * (r + ‖h‖)) ^ m ≤
      (m + 1) * (2 * (r + ‖h‖) - 2 * r) * (2 * r + 2) ^ m :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (by linarith))
  nlinarith [h1, h3]

/-- Near the origin: the weighted translation integral is integrable. -/
private theorem sgpair_near (m : ℕ) (c : Fin (m + 1) → ℝ) {r s : ℝ} (hr : 0 < r)
    (hs : s < 1 / 2) :
    ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
        (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2) *
        ENNReal.ofReal ((‖h‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s))⁻¹) < ⊤ := by
  set K := 4 * ((m : ℝ) + 1) * (2 * r + 2) ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  set α : ℝ := m + 2 * s with hα
  have hI : IntegrableOn (fun h : EuclideanSpace ℝ (Fin (m + 1)) ↦ K * ‖h‖ ^ (-α))
      (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := K) (α := α) (r := 1) (by simp) ?_ ?_
      ((measurable_norm.pow_const _).const_mul K).aestronglyMeasurable
    · simp only [finrank_euclideanSpace_fin]
      rw [hα]; push_cast; linarith
    · exact Filter.Eventually.of_forall fun h ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (setLIntegral_mono' Metric.isOpen_ball.measurableSet
    (g := fun h ↦ ENNReal.ofReal (K * ‖h‖ ^ (-α))) fun h hh ↦ ?_) hI.lintegral_lt_top
  have hn : ‖h‖ < 1 := by simpa using hh
  by_cases h0 : h = 0
  · subst h0
    simp
  · have hpos : 0 < ‖h‖ := norm_pos_iff.2 h0
    refine (mul_le_mul_left (sgpair_translate_small m c hr h hn.le) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -α = 1 - (((m + 1 : ℕ) : ℝ) + 2 * s) by rw [hα]; push_cast; ring, Real.rpow_sub hpos,
      Real.rpow_one, div_eq_mul_inv]
    ring

/-- Away from the origin: the weighted translation integral is integrable. -/
private theorem sgpair_far (m : ℕ) (c : Fin (m + 1) → ℝ) {r s : ℝ} (hr : 0 < r) (hs0 : 0 < s) :
    ∫⁻ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)ᶜ,
      (∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
        (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2) *
        ENNReal.ofReal ((‖h‖ ^ (((m + 1 : ℕ) : ℝ) + 2 * s))⁻¹) < ⊤ := by
  set p : ℝ := ((m + 1 : ℕ) : ℝ) + 2 * s with hp
  have hp0 : 0 < p := by rw [hp]; positivity
  set K := 2 * (2 * r) ^ (m + 1) * 2 ^ p with hK
  have hI : Integrable (fun h : EuclideanSpace ℝ (Fin (m + 1)) ↦ K * (1 + ‖h‖) ^ (-p)) :=
    (integrable_one_add_norm (by simp only [finrank_euclideanSpace_fin, hp]; linarith)).const_mul K
  refine lt_of_le_of_lt ((setLIntegral_mono' (Metric.isOpen_ball.isClosed_compl.measurableSet)
    (g := fun h ↦ ENNReal.ofReal (K * (1 + ‖h‖) ^ (-p))) fun h hh ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)) hI.lintegral_lt_top
  have hn : 1 ≤ ‖h‖ := by simpa using hh
  have hw : (‖h‖ ^ p)⁻¹ ≤ 2 ^ p * (1 + ‖h‖) ^ (-p) := by
    calc (‖h‖ ^ p)⁻¹ = 2 ^ p * ((2 * ‖h‖) ^ p)⁻¹ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 2 ^ p * ((1 + ‖h‖) ^ p)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (by linarith) hp0.le)) (by positivity)
      _ = _ := by rw [Real.rpow_neg (by positivity)]
  have hV : ∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (2 * r) ^ (m + 1)) := by
    refine (sgpair_translate_le_two c r h).trans ?_
    rw [sgpair_volume_box c hr, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine (mul_le_mul' hV (ENNReal.ofReal_le_ofReal hw)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), hK]
  congr 1
  ring

/-- **The Gagliardo energy of a box indicator is finite** for `0 < s < 1/2`. -/
theorem sgpair_energy_box_ne_top {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) (c : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) :
    SpontaneousStochasticity.Fractional.fractionalEnergy s volume
      ((sgpairBox c r).indicator (fun _ ↦ (1 : ℝ))) ≠ ⊤ := by
  rcases d with _ | m
  · have e : ∀ x y : EuclideanSpace ℝ (Fin 0), y = x := fun x y ↦ Subsingleton.elim y x
    unfold SpontaneousStochasticity.Fractional.fractionalEnergy
    refine ne_of_eq_of_ne ((lintegral_congr fun x ↦ (lintegral_congr fun y ↦ ?_).trans
      lintegral_zero).trans lintegral_zero) ENNReal.zero_ne_top
    rw [e x y]
    simp
  · rw [sgpair_energy_eq s (measurable_const.indicator (sgpair_measurableSet_box c r)),
      ← lintegral_add_compl _ (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1)).measurableSet]
    exact (ENNReal.add_lt_top.2 ⟨sgpair_near m c hr hs, sgpair_far m c hr hs0⟩).ne

end IntermittentField
