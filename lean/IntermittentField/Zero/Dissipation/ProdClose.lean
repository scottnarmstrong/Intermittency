module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Zero.Dissipation.Moment

/-! # Products of `L²`-close functions (09:10)

If `u, u'` are in `L²` and `v, v'` are within `δ ∈ L²` of them, then `v v'` is integrable and
`|E v v' − E u u'| ≤ θ/2 (E u² + E u'²) + (1/θ + 1) E δ²` for every `θ > 0`
(`zdiss_mul_close`); `zdiss_integral_sq_le` bounds `E δ²` by the `L²` norm of `δ`.
-/

public section

open MeasureTheory Filter Topology AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A nonnegative function with `L²` norm at most `ε` has `δ²` integrable with integral at most `ε²`. -/
theorem zdiss_integral_sq_le {P : Measure Ω} {δ : Ω → ℝ} (h0 : ∀ ω, 0 ≤ δ ω)
    (hm : AEMeasurable δ P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm δ (ENNReal.ofReal 2) P ≤ ENNReal.ofReal ε) :
    Integrable (fun ω ↦ δ ω ^ 2) P ∧ ∫ ω, δ ω ^ 2 ∂P ≤ ε ^ 2 := by
  have h1 := zdiss_lintegral_rpow_le h0 hm (q := 2) two_pos hε h
  simp only [Real.rpow_two] at h1
  have hnn : ∀ ω, 0 ≤ δ ω ^ 2 := fun ω ↦ sq_nonneg _
  have hi : Integrable (fun ω ↦ δ ω ^ 2) P := ⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- The pointwise form of the product estimate. -/
theorem zdiss_mul_close_pt {θ : ℝ} (hθ : 0 < θ) {u u' v v' δ : ℝ} (h1 : |u - v| ≤ δ)
    (h2 : |u' - v'| ≤ δ) :
    |v * v' - u * u'| ≤ θ / 2 * (u ^ 2 + u' ^ 2) + (1 / θ + 1) * δ ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have e : v * v' - u * u' = (v - u) * v' + u * (v' - u') := by ring
  have hv' : |v'| ≤ |u'| + δ := by
    calc |v'| = |u' - (u' - v')| := by ring_nf
      _ ≤ |u'| + |u' - v'| := abs_sub _ _
      _ ≤ _ := by linarith
  have a1 : |(v - u) * v'| ≤ δ * (|u'| + δ) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul h1 hv' (abs_nonneg _) hδ
  have a2 : |u * (v' - u')| ≤ |u| * δ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have b1 := dpair_abs_mul_le hθ δ u'
  have b2 := dpair_abs_mul_le hθ δ u
  rw [abs_mul, abs_of_nonneg hδ] at b1 b2
  have c : δ ^ 2 / (2 * θ) + δ ^ 2 / (2 * θ) = 1 / θ * δ ^ 2 := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith [sq_abs u, sq_abs u']

/-- **Products of close functions** (09:10). -/
theorem zdiss_mul_close {P : Measure Ω} {u u' v v' δ : Ω → ℝ} (hu : AEMeasurable u P)
    (hu' : AEMeasurable u' P) (hv : AEMeasurable v P) (hv' : AEMeasurable v' P)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) P)
    (hu'2 : Integrable (fun ω ↦ u' ω ^ 2) P) (hδ2 : Integrable (fun ω ↦ δ ω ^ 2) P)
    (h1 : ∀ᵐ ω ∂P, |u ω - v ω| ≤ δ ω) (h2 : ∀ᵐ ω ∂P, |u' ω - v' ω| ≤ δ ω) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ v ω * v' ω) P ∧
      |∫ ω, v ω * v' ω ∂P - ∫ ω, u ω * u' ω ∂P| ≤
        θ / 2 * (∫ ω, u ω ^ 2 ∂P + ∫ ω, u' ω ^ 2 ∂P) + (1 / θ + 1) * ∫ ω, δ ω ^ 2 ∂P := by
  have hsq : ∀ {w x : Ω → ℝ}, AEMeasurable w P → Integrable (fun ω ↦ x ω ^ 2) P →
      Integrable (fun ω ↦ δ ω ^ 2) P → (∀ᵐ ω ∂P, |x ω - w ω| ≤ δ ω) →
      Integrable (fun ω ↦ w ω ^ 2) P := by
    intro w x hw hx hd hxw
    refine Integrable.mono' ((hx.const_mul 2).add (hd.const_mul 2)) (hw.pow_const 2).aestronglyMeasurable
      (hxw.mono fun ω h ↦ ?_)
    have h' := abs_le.1 h
    have hδ0 : 0 ≤ δ ω := (abs_nonneg _).trans h
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsqd : (x ω - w ω) ^ 2 ≤ δ ω ^ 2 := sq_le_sq' h'.1 h'.2
    nlinarith [sq_nonneg (2 * x ω - w ω)]
  have hv2 := hsq hv hu2 hδ2 h1
  have hv'2 := hsq hv' hu'2 hδ2 h2
  have hprod : ∀ {a b : Ω → ℝ}, AEMeasurable a P → AEMeasurable b P →
      Integrable (fun ω ↦ a ω ^ 2) P → Integrable (fun ω ↦ b ω ^ 2) P →
      Integrable (fun ω ↦ a ω * b ω) P := by
    intro a b ha hb ha2 hb2
    refine Integrable.mono' ((ha2.add hb2).div_const 2) (ha.mul hb).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a ω + b ω), sq_nonneg (a ω - b ω)]
  have hvv := hprod hv hv' hv2 hv'2
  have huu := hprod hu hu' hu2 hu'2
  refine ⟨hvv, ?_⟩
  rw [← integral_sub hvv huu, ← Real.norm_eq_abs]
  have hg : Integrable (fun ω ↦ θ / 2 * (u ω ^ 2 + u' ω ^ 2) + (1 / θ + 1) * δ ω ^ 2) P :=
    ((hu2.add hu'2).const_mul _).add (hδ2.const_mul _)
  refine (norm_integral_le_of_norm_le hg ((h1.and h2).mono fun ω h ↦ ?_)).trans (le_of_eq ?_)
  · simpa only [Real.norm_eq_abs] using zdiss_mul_close_pt hθ h.1 h.2
  · have hg1 : Integrable (fun ω ↦ θ / 2 * (u ω ^ 2 + u' ω ^ 2)) P := (hu2.add hu'2).const_mul _
    have hg2 : Integrable (fun ω ↦ (1 / θ + 1) * δ ω ^ 2) P := hδ2.const_mul _
    rw [integral_add hg1 hg2, integral_const_mul, integral_const_mul, integral_add hu2 hu'2]

/-- The average of a constant over a finite set of cells is at most the constant (if `≥ 0`). -/
theorem zdiss_cellAvg_const_le {S : Set (Fin d → ℤ)} (hS : S.Finite) {c : ℝ} (hc : 0 ≤ c) :
    cellAvg S (fun _ ↦ c) ≤ c := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · simp [h0, hc]
  · rw [mul_comm, mul_div_assoc, div_self (by positivity), mul_one]

/-- **The product estimate averaged over cells** (09:10). -/
theorem zdiss_cellAvg_close {P : Measure Ω} {S : Set (Fin d → ℤ)} (hS : S.Finite)
    {u u' v v' : (Fin d → ℤ) → Ω → ℝ} {δ : Ω → ℝ} {θ Es η Q b : ℝ} (hθ : 0 < θ)
    (hu : ∀ y ∈ S, AEMeasurable (u y) P) (hu' : ∀ y ∈ S, AEMeasurable (u' y) P)
    (hv : ∀ y ∈ S, AEMeasurable (v y) P) (hv' : ∀ y ∈ S, AEMeasurable (v' y) P)
    (hu2 : ∀ y ∈ S, Integrable (fun ω ↦ u y ω ^ 2) P)
    (hu'2 : ∀ y ∈ S, Integrable (fun ω ↦ u' y ω ^ 2) P)
    (hδ2 : Integrable (fun ω ↦ δ ω ^ 2) P) (hb : ∫ ω, δ ω ^ 2 ∂P ≤ b)
    (h1 : ∀ y ∈ S, ∀ᵐ ω ∂P, |u y ω - v y ω| ≤ δ ω)
    (h2 : ∀ y ∈ S, ∀ᵐ ω ∂P, |u' y ω - v' y ω| ≤ δ ω)
    (hq : cellAvg S (fun y ↦ ∫ ω, u y.1 ω ^ 2 ∂P) ≤ Q)
    (hq' : cellAvg S (fun y ↦ ∫ ω, u' y.1 ω ^ 2 ∂P) ≤ Q)
    (hcross : |cellAvg S (fun y ↦ ∫ ω, u y.1 ω * u' y.1 ω ∂P) - Es| ≤ η) :
    (∀ y ∈ S, Integrable (fun ω ↦ v y ω * v' y ω) P) ∧
      |cellAvg S (fun y ↦ ∫ ω, v y.1 ω * v' y.1 ω ∂P) - Es| ≤ η + θ * Q + (1 / θ + 1) * b := by
  have hy := fun y (hyS : y ∈ S) ↦ zdiss_mul_close (hu y hyS) (hu' y hyS) (hv y hyS) (hv' y hyS)
    (hu2 y hyS) (hu'2 y hyS) hδ2 (h1 y hyS) (h2 y hyS) hθ
  refine ⟨fun y hyS ↦ (hy y hyS).1, ?_⟩
  have hF := dpair_cellAvg_abs_le hS (F := fun y : S ↦ ∫ ω, v y.1 ω * v' y.1 ω ∂P -
      ∫ ω, u y.1 ω * u' y.1 ω ∂P) (p := fun y ↦ ∫ ω, u y.1 ω ^ 2 ∂P)
    (q := fun y ↦ ∫ ω, u' y.1 ω ^ 2 ∂P) (W := fun _ ↦ ∫ ω, δ ω ^ 2 ∂P) (c₁ := θ / 2) (c₂ := θ / 2)
    (c₃ := 1 / θ + 1) fun y ↦ by
      have := (hy y.1 y.2).2
      linarith
  rw [dpair_cellAvg_sub hS] at hF
  have hW := zdiss_cellAvg_const_le hS (c := ∫ ω, δ ω ^ 2 ∂P) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hθ1 : 0 ≤ 1 / θ + 1 := by positivity
  have := mul_le_mul_of_nonneg_left (hW.trans hb) hθ1
  calc _ = |(cellAvg S (fun y ↦ ∫ ω, v y.1 ω * v' y.1 ω ∂P) -
        cellAvg S (fun y ↦ ∫ ω, u y.1 ω * u' y.1 ω ∂P)) +
        (cellAvg S (fun y ↦ ∫ ω, u y.1 ω * u' y.1 ω ∂P) - Es)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by nlinarith [hF, hcross, hq, hq', this])

end IntermittentField
