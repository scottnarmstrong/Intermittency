module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Moment bounds from a fixed-step excess contraction

AZ, Section 14, lines 155–167. A measurable majorant propagates the initial bound and the local
comparison errors.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace AnomalousScaling

private noncomputable def incExcessMajorant {Ω : Type*} (t : ℕ) (ht : 0 < t)
    (B : Ω → ℝ) (G : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  if k < t then B else (1 / 3 : ℝ) • incExcessMajorant t ht B G (k - t) + G (k - t)
termination_by k
decreasing_by omega

/-- If the forcing has (L^q) norm at most (H) after removing the growth
factor (
ho^k), every excess admits a majorant with moment bound
((D+2H)
ho^k). The excess itself need not have been shown measurable. -/
theorem inc_excess_iteration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {t : ℕ} (ht : 0 < t) {ρ D H : ℝ}
    (hρ : 1 ≤ ρ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    {B : Ω → ℝ} {G E : ℕ → Ω → ℝ}
    (hB : Measurable B) (hG : ∀ k, Measurable (G k))
    (hB₀ : ∀ ω, 0 ≤ B ω) (hG₀ : ∀ k ω, 0 ≤ G k ω)
    (hBn : eLpNorm B q μ ≤ ENNReal.ofReal D)
    (hGn : ∀ k, eLpNorm (G k) q μ ≤ ENNReal.ofReal H)
    (hinit : ∀ᵐ ω ∂μ, ∀ k < t, E k ω ≤ B ω)
    (hstep : ∀ᵐ ω ∂μ, ∀ k,
      E (k + t) ω ≤ (1 / 3 : ℝ) * E k ω + ρ ^ k * G k ω) :
    ∃ Z : ℕ → Ω → ℝ, (∀ k, Measurable (Z k)) ∧ (∀ k ω, 0 ≤ Z k ω) ∧
      (∀ k, eLpNorm (Z k) q μ ≤ ENNReal.ofReal ((D + 2 * H) * ρ ^ k)) ∧
      ∀ᵐ ω ∂μ, ∀ k, E k ω ≤ Z k ω := by
  let W := incExcessMajorant t ht B G
  have hdef (k : ℕ) : W k = if k < t then B else (1 / 3 : ℝ) • W (k - t) + G (k - t) :=
    incExcessMajorant.eq_def ..
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hW (k : ℕ) : Measurable (W k) ∧ (∀ ω, 0 ≤ W k ω) ∧
      eLpNorm (W k) q μ ≤ ENNReal.ofReal (D + 2 * H) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [hdef]
      split_ifs with hk
      · exact ⟨hB, hB₀, hBn.trans (ENNReal.ofReal_le_ofReal (by linarith only [hH]))⟩
      · obtain ⟨hm, hn, hb⟩ := ih (k - t) (by omega)
        refine ⟨(hm.const_smul _).add (hG _), fun ω ↦
          add_nonneg (mul_nonneg (by norm_num) (hn ω)) (hG₀ _ _), ?_⟩
        calc
          _ ≤ eLpNorm ((1 / 3 : ℝ) • W (k - t)) q μ + eLpNorm (G (k - t)) q μ :=
            eLpNorm_add_le hq
          _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal (D + 2 * H) + ENNReal.ofReal H := by
            rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
            exact add_le_add (mul_le_mul_right hb _) (hGn _)
          _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
              ← ENNReal.ofReal_add (by positivity) hH]
            exact ENNReal.ofReal_le_ofReal (by linarith only [hD, hH])
  refine ⟨fun k ↦ ρ ^ k • W k, fun k ↦ (hW k).1.const_smul _, fun k ω ↦
    mul_nonneg (pow_nonneg hρ₀ k) ((hW k).2.1 ω), ?_, ?_⟩
  · intro k
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (pow_nonneg hρ₀ _), mul_comm,
      ENNReal.ofReal_mul (by positivity : 0 ≤ D + 2 * H)]
    exact mul_le_mul_left (hW k).2.2 _
  · filter_upwards [hinit, hstep] with ω hi hs
    intro k
    change E k ω ≤ ρ ^ k * W k ω
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [hdef]
      split_ifs with hk
      · exact (hi k hk).trans (le_mul_of_one_le_left (hB₀ ω) (one_le_pow₀ hρ))
      · have hk' : k - t + t = k := Nat.sub_add_cancel (by omega)
        have h := hs (k - t)
        rw [hk'] at h
        have haux := ih (k - t) (by omega)
        refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left haux (by norm_num)) le_rfl)).trans ?_
        change (1 / 3 : ℝ) * (ρ ^ (k - t) * W (k - t) ω) + ρ ^ (k - t) * G (k - t) ω ≤
          ρ ^ k * ((1 / 3 : ℝ) * W (k - t) ω + G (k - t) ω)
        rw [mul_left_comm (1 / 3 : ℝ), ← mul_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (by omega))
          (add_nonneg (mul_nonneg (by norm_num) ((hW (k - t)).2.1 ω)) (hG₀ _ _))

end AnomalousScaling
