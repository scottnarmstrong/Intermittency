module

public import AnomalousScaling.LocalStability.Modified34.Modified
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The exceptional event for the far adjoint

The fourth-moment estimate on the complement of the small-error event in
AZ, `sections/12-local-stability.tex:363`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Fourth-moment Markov bound for the sum of the two chain errors. The factor (j^4) is
part of the constant since (j) is fixed in (Q2). -/
theorem exists_loc_far_bad_event_le (d j : ℕ) [NeZero d] {cstar ca : ℝ}
    (hc : 0 < cstar) (hca : 0 < ca) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (h : ℕ), γ * (h : ℝ) ^ 4 ≤ 1 →
        ∀ (n L' L m : ℤ), n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m →
          L - L' = (j * h : ℕ) → ∀ i : pairIndex d n L' L m,
          let S := Finset.Icc (farScale d L') (L - 1)
          let z' := latticePt n i.1.2
          let E := fun ω ↦ ∑ l ∈ S,
            (locModifiedError M z' L' L L l ω + locModifiedError M z' L' L m l ω)
          Measurable[farSigma M i ⊔ sigmaIoc M L' m] E ∧ Measurable E ∧
            M.P.toMeasure {ω | ca < E ω} ≤ ENNReal.ofReal (C * γ) := by
  obtain ⟨K, γ₀, hK, hγ₀, hmodified⟩ := loc_modified d hc
  refine ⟨((j : ℝ) * K / ca) ^ 4, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hR hγ h hh n L' L m hs hgap i S z' E
  have hγpos : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hb (l : ℤ) (hl : l ∈ S) :=
    hmodified γ M hM hR hγ n L' L m hs i l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
  refine ⟨Finset.measurable_sum _ (fun l hl ↦ (hb l hl).1.add (hb l hl).2.1),
    Finset.measurable_sum _ (fun l hl ↦ (hb l hl).2.2.1.add (hb l hl).2.2.2.1), ?_⟩
  have hoff : 0 ≤ farOffset d := by
    unfold farOffset
    have hc' : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := Int.ceil_nonneg
      (Real.logb_nonneg (by norm_num)
        (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := d))))
    omega
  have hcard : S.card ≤ j * h := by
    dsimp [S, farScale]
    rw [Int.card_Icc]
    omega
  let B : ℝ := ((j : ℝ) * h) * (K * Real.sqrt γ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm : eLpNorm E 4 M.P.toMeasure ≤ ENNReal.ofReal B := by
    rw [show E = ∑ l ∈ S, (fun ω ↦ locModifiedError M z' L' L L l ω + locModifiedError M z' L' L m l ω) by
      funext ω
      rw [Finset.sum_apply]]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun l hl ↦
      (eLpNorm_add_le (by norm_num)).trans (hb l hl).2.2.2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hcard
  have hsub : {ω | ca < E ω} ⊆ {ω | ENNReal.ofReal ca ≤ ‖E ω‖ₑ} := by
    intro ω hω
    change ca < E ω at hω
    change ENNReal.ofReal ca ≤ ‖E ω‖ₑ
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hca.le.trans hω.le)]
    exact ENNReal.ofReal_le_ofReal hω.le
  refine (measure_mono hsub).trans ((meas_ge_le_mul_pow_eLpNorm_enorm M.P.toMeasure
    (p := 4) (by norm_num) (by simp) (ENNReal.ofReal_ne_zero_iff.2 hca) (by simp)).trans ?_)
  rw [show (4 : ℝ≥0∞).toReal = 4 by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num,
    ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  refine (mul_le_mul' le_rfl (pow_le_pow_left' hnorm 4)).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hca, ← mul_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hca.le),
    ← ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.2 hca.le) hB)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq := Real.sq_sqrt hγpos.le
  calc
    (ca⁻¹ * B) ^ 4 = ((j : ℝ) * K / ca) ^ 4 * ((h : ℝ) ^ 4 * γ) * γ := by
      dsimp [B]
      simp only [mul_pow]
      rw [show Real.sqrt γ ^ 4 = γ ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]]
      ring
    _ ≤ ((j : ℝ) * K / ca) ^ 4 * γ := by
      have hh' : (h : ℝ) ^ 4 * γ ≤ 1 := by rwa [mul_comm]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hγpos.le hh') (by positivity)

end AnomalousScaling.LocalStability
