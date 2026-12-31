module

public import Algsuperdiff.Section4.Probability.ScalesConcentration.Statement
import AnomalousScaling.Prelim.HomogDet2.Concentration

/-!
# Applying ABK26 (D.3) to extended-nonnegative arrays

The entries are finite almost surely by the moment bound, so this is
`AnomalousScaling.concentration_for_scales_columns` for their real parts, with columns
independent in residue classes modulo three.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Section4.Probability.ScalesConcentration
open scoped ENNReal

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- ABK26 (D.3) on a possibly short window, for extended-nonnegative
entries with unit q-th moments. -/
theorem pre_count_array_concentration (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℤ → ℤ → Ω → ℝ≥0∞) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s) (hs₁ : s ≤ 1) (hsq : 1 ≤ s * q)
    (hF : ∀ k j, Measurable (F k j))
    (hmom : ∀ k j, ∫⁻ ω, F k j ω ^ q ∂P ≤ 1)
    (hind : ∀ b : ℤ, iIndepFun (fun (j : ℤ) (ω : Ω) k ↦ F k (j * 3 + b) ω) P)
    (n : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hu : 9 * s⁻¹ * Cstar ^ (1 / q) * (θ / 4) ^ (-1 / q) ≤ u) :
    P {ω | θ * ((n : ℝ) + 1) <
      ((Finset.Icc (0 : ℤ) (n : ℤ)).filter
        fun k ↦ ENNReal.ofReal u < ∑' j : ℤ, ENNReal.ofReal (wt s k j) * F k j ω).card} ≤
      ENNReal.ofReal (Real.exp (-(s * q * θ) / 48 * ((n : ℝ) + 1))) := by
  classical
  have hq₀ := zero_lt_one.trans_le hq
  have hXm (k j : ℤ) : ∫⁻ ω, ENNReal.ofReal ((F k j ω).toReal ^ q) ∂P ≤ 1 := by
    refine (lintegral_mono fun ω ↦ ?_).trans (hmom k j)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq₀.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq₀.le
  have hXi : ColumnsIndep P (fun k j ω ↦ (F k j ω).toReal) 3 := fun b ↦
    (hind b).comp (fun _ (f : ℤ → ℝ≥0∞) (k : ℤ) ↦ (f k).toReal)
      fun _ ↦ Measurable.of_eval fun k ↦ (measurable_pi_apply k).ennreal_toReal
  have hfin : ∀ᵐ ω ∂P, ∀ k j, F k j ω ≠ ∞ := by
    refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ?_
    filter_upwards [ae_lt_top ((hF k j).pow_const q)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hmom k j))] with ω h htop
    rw [htop, ENNReal.top_rpow_of_pos hq₀] at h
    exact lt_irrefl _ h
  have h := concentration_for_scales_columns (P := P) (r := 3) hq hs hs₁ hsq (by decide)
    (fun k j ↦ (hF k j).ennreal_toReal) (fun _ _ _ ↦ ENNReal.toReal_nonneg) hXm hXi n hθ hθ₁
  refine (measure_mono_ae ?_).trans (h.trans_eq (by norm_num))
  filter_upwards [hfin] with ω hω hbad
  change θ * ((n : ℝ) + 1) < _ at hbad
  refine hbad.trans_le (Nat.cast_le.2 (Finset.card_le_card
    (Finset.monotone_filter_right _ fun k _ hk ↦ ?_)))
  have hrow : ∑' j : ℤ, ENNReal.ofReal (wt s k j * (F k j ω).toReal) =
      ∑' j : ℤ, ENNReal.ofReal (wt s k j) * F k j ω :=
    tsum_congr fun j ↦ by
      rw [ENNReal.ofReal_mul (wt_nonneg s k j), ENNReal.ofReal_toReal (hω k j)]
  rw [hrow]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hk
  norm_num only
  exact hu

end AnomalousScaling
