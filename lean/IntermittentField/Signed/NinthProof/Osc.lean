module

public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Limit.Meas

/-!
# A continuous function is constant on an open set iff its cube oscillation vanishes

`sections/07-inviscid.tex:297-300`. The event "`u⁰₀[e]` is constant on `A_*`" is a.s. the event that the `L²`
oscillation `M(A_*; u⁰₀[e])` vanishes; this form is measurable up to null sets (`cnproof_aemeasurable_osc`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support

namespace IntermittentField

variable {d : ℕ}

/-- For a continuous `u`, the cube oscillation on a nonempty bounded open set vanishes iff `u` is constant there. -/
theorem cnproof_const_iff_osc {Q : Set (Vec d)} (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hne : Q.Nonempty)
    (l : ℤ) {u : Vec d → ℝ} (hu : Continuous u) :
    (∃ a : ℝ, ∀ x ∈ Q, u x = a) ↔ cubeOscillation Q l u = 0 := by
  have hfin : volume Q ≠ ⊤ := hb.measure_lt_top.ne
  have hpos : 0 < (volume Q).toReal := ENNReal.toReal_pos (hQ.measure_pos volume hne).ne' hfin
  have h3 : (3 : ℝ) ^ (-l) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  unfold cubeOscillation normalizedL2On volumeAverage
  rw [mul_eq_zero, or_iff_right h3, Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.2 hpos.le)
    (integral_nonneg fun x ↦ sq_nonneg _)), mul_eq_zero, or_iff_right (inv_pos.2 hpos).ne']
  set c : ℝ := (volume Q).toReal⁻¹ * ∫ x in Q, u x
  constructor
  · rintro ⟨a, ha⟩
    have hc : c = a := by
      simp only [c]
      rw [setIntegral_congr_fun hQ.measurableSet ha, setIntegral_const, smul_eq_mul]
      field_simp
      simp [Measure.real]
    rw [setIntegral_congr_fun hQ.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by simp [ha x hx, hc]]
    simp
  · intro h
    have hcont : Continuous fun x ↦ (u x - c) ^ 2 := (hu.sub continuous_const).pow 2
    have hint : IntegrableOn (fun x ↦ (u x - c) ^ 2) Q volume :=
      (hcont.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    have hz := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u x - c)) hint).1 h
    have heq := Measure.eqOn_open_of_ae_eq (f := fun x ↦ (u x - c) ^ 2) (g := fun _ ↦ 0) hz hQ
      hcont.continuousOn continuousOn_const
    exact ⟨c, fun x hx ↦ by simpa [sub_eq_zero] using heq hx⟩

end IntermittentField
