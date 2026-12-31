module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Kunita.Strat.Remainder
import MatrixChaos.Composition.Kunita.Strat.Step
import MatrixChaos.Composition.Kunita.Sum.Hessian
import MatrixChaos.Composition.L2.Freeze
import MatrixChaos.Composition.Moments.Jets

/-! # One step of the Stratonovich correction

For a step `[u, u']` of size `s²` and points `Y` (known at `u`) and `Y'` (known at `u'`) with
`Y' - Y = -c f(Y) + ρ`, where `f = V_{u'} - V_u`, the non-martingale part of the difference of the
Stratonovich and the Itô terms,
`θ c (f(Y') - f(Y)) + θ c² f'(Y) f(Y) = θ c (f'(Y) ρ + r)`, with `r` the Taylor remainder,
has a measurable majorant of first moment `O(s³ + r s²)`, where `E ‖ρ‖² ≤ r² s²`. (For a merely
continuous coefficient `c` only `r → 0` holds, not `r = O(s)`.) The moments of `ρ`, of `Y' - Y` (order
`s`) and of `Y`, `Y'` (bounded of order 8) are the hypotheses (`sections/07-pf-composition.tex:3`, Kun86 Thm
2.4.3).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem strat_pow_eight_le (m : ℝ) (hm : 0 ≤ m) : (1 + m) ^ 8 ≤ 256 * (1 + m ^ 8) := by
  rcases le_total m 1 with h1 | h1
  · have : (1 + m) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    nlinarith [pow_nonneg hm 8]
  · have : (1 + m) ^ 8 ≤ (2 * m) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    rw [mul_pow] at this
    nlinarith [pow_nonneg hm 8]

/-- The moments of the weight `(1 + max ‖Y‖ ‖Y'‖)²`. -/
private theorem strat_lintegral_weight_le {Y Y' : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable Y)
    (hY' : Measurable Y') {M : ℝ} (hM : 0 ≤ M) (h1 : ∫⁻ ω, ‖Y ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M)
    (h2 : ∫⁻ ω, ‖Y' ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 2) ^ 4 ∂P ≤
      ENNReal.ofReal (256 + 512 * M) := by
  have hpt : ∀ ω, ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 2) ^ 4 ≤
      256 + 256 * ‖Y ω‖ₑ ^ 8 + 256 * ‖Y' ω‖ₑ ^ 8 := fun ω => by
    have e : ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 2) ^ 4 =
        ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 8) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
    rw [e]
    refine (ENNReal.ofReal_le_ofReal (strat_pow_eight_le _ (by positivity))).trans ?_
    have hm : max ‖Y ω‖ ‖Y' ω‖ ^ 8 ≤ ‖Y ω‖ ^ 8 + ‖Y' ω‖ ^ 8 := by
      rcases max_cases ‖Y ω‖ ‖Y' ω‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        nlinarith [pow_nonneg (norm_nonneg (Y ω)) 8, pow_nonneg (norm_nonneg (Y' ω)) 8]
    calc ENNReal.ofReal (256 * (1 + max ‖Y ω‖ ‖Y' ω‖ ^ 8))
        ≤ ENNReal.ofReal (256 * (1 + (‖Y ω‖ ^ 8 + ‖Y' ω‖ ^ 8))) := by gcongr
      _ = 256 + 256 * ‖Y ω‖ₑ ^ 8 + 256 * ‖Y' ω‖ₑ ^ 8 := by
        have ea : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ₑ ^ 8 = ENNReal.ofReal (‖z‖ ^ 8) := fun z => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [ea, ea, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
          (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [mul_add, add_assoc]
  calc ∫⁻ ω, ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 2) ^ 4 ∂P
      ≤ ∫⁻ ω, (256 + 256 * ‖Y ω‖ₑ ^ 8 + 256 * ‖Y' ω‖ₑ ^ 8) ∂P := lintegral_mono hpt
    _ = 256 + 256 * ∫⁻ ω, ‖Y ω‖ₑ ^ 8 ∂P + 256 * ∫⁻ ω, ‖Y' ω‖ₑ ^ 8 ∂P := by
        rw [lintegral_add_left (f := fun ω => 256 + 256 * ‖Y ω‖ₑ ^ 8)
          (measurable_const.add ((hY.enorm.pow_const 8).const_mul _)),
          lintegral_add_left (f := fun _ => (256 : ℝ≥0∞)) measurable_const,
          lintegral_const_mul _ (hY.enorm.pow_const 8),
          lintegral_const_mul _ (hY'.enorm.pow_const 8), lintegral_const, measure_univ, mul_one]
    _ ≤ 256 + 256 * ENNReal.ofReal M + 256 * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (256 + 512 * M) := by
        rw [show (256 + 512 * M : ℝ) = 256 + 256 * M + 256 * M by ring,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp

/-- **A majorant of the non-martingale part of one step.** -/
theorem IsFlowDriver.exists_step_majorant (h : IsFlowDriver P 𝓕 s₀ Λ V) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0} {s : ℝ}, s₀ ≤ u → u ≤ u' → u' ≤ Λ → 0 < s →
      s ^ 2 = ((u' - u : ℝ≥0) : ℝ) → ∀ {θ c B K M r : ℝ}, |c| ≤ B → 0 ≤ K → 0 ≤ M → 0 ≤ r →
      ∀ {Y Y' : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] Y → Measurable[𝓕 u'] Y' →
      ∫⁻ ω, ‖Y' ω - Y ω + c • (V u' ω (Y ω) - V u ω (Y ω))‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (r ^ 2 * s ^ 2) →
      ∫⁻ ω, ‖Y' ω - Y ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * s ^ 4) →
      ∫⁻ ω, ‖Y ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M → ∫⁻ ω, ‖Y' ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M →
      ∃ g : Ω → ℝ≥0∞, Measurable g ∧
        (∀ ω, ‖(θ * c) • (V u' ω (Y' ω) - V u ω (Y' ω) - (V u' ω (Y ω) - V u ω (Y ω))) +
          (θ * c ^ 2) • fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)
            (V u' ω (Y ω) - V u ω (Y ω))‖ₑ ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal (C * (|θ| * B * (1 + K + M)) * (s ^ 3 + r * s ^ 2)) := by
  obtain ⟨A₂, hA₂, hder⟩ := h.exists_lintegral_fderiv_sq_le
  obtain ⟨CH, hCH, hhes⟩ := h.exists_hessian_majorant
  refine ⟨A₂ + CH + 513, by positivity, fun {u u'} {s} hu huu' hu' hs hss {θ c B K M r} hcB hK hM hr
    {Y Y'} hY hY' hρ hZ h1 h2 => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans hcB
  have hδ : ((u' - u : ℝ≥0) : ℝ) = s ^ 2 := hss.symm
  set f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ω z => V u' ω z - V u ω z
    with hf
  have hYm : Measurable Y := hY.mono (h.le u) le_rfl
  have hY'm : Measurable Y' := hY'.mono (h.le u') le_rfl
  have hfY : Measurable fun ω => f ω (Y ω) :=
    (h.measurable_increment_comp hu huu' hu' (hY.mono (h.mono u u' hu huu') le_rfl)).mono
      (h.le u') le_rfl
  obtain ⟨hDm, hD⟩ := hder hu huu' hu' hY
  obtain ⟨Θ, hΘm, hΘ, hΘy⟩ := hhes hu huu' hu'
  have hΘ' : ∫⁻ ω, Θ ω ^ (d + 2) ∂P ≤ ENNReal.ofReal (CH * s ^ (d + 2)) := by
    refine hΘ.trans (le_of_eq ?_)
    rw [hδ, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (d + 2)]
    congr 3
    push_cast
    ring
  have hΘ4 := strat_lintegral_pow_le (P := P) (p := 4) (q := d + 2) (by omega) hs hCH hΘ'
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((1 + max ‖Y ω‖ ‖Y' ω‖) ^ 2) with hW
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp
    ((measurable_const.add (hYm.norm.max hY'm.norm)).pow_const 2)
  have hW4 := strat_lintegral_weight_le hYm hY'm hM h1 h2
  have hzm : Measurable fun ω => ‖Y' ω - Y ω‖ₑ := (hY'm.sub hYm).enorm
  have hrem := strat_lintegral_remainder_le (P := P) (z := fun ω => ‖Y' ω - Y ω‖ₑ) hΘm hWm hs
    (by positivity) (by positivity) hK hΘ4 hW4 hZ
  have hρm : Measurable fun ω => ‖Y' ω - Y ω + c • f ω (Y ω)‖ₑ :=
    ((hY'm.sub hYm).add (hfY.const_smul c)).enorm
  have hmul := strat_lintegral_mul_le (P := P) (f := fun ω => ‖fderiv ℝ (f ω) (Y ω)‖ₑ)
    (g := fun ω => ‖Y' ω - Y ω + c • f ω (Y ω)‖ₑ) hDm (σ := r + s) (α := A₂ * s ^ 2)
    (β := r ^ 2 * s ^ 2) (by positivity) (by positivity) (by positivity) (by simpa [hδ] using hD) hρ
  refine ⟨fun ω => ENNReal.ofReal (|θ| * B) * (‖fderiv ℝ (f ω) (Y ω)‖ₑ *
    ‖Y' ω - Y ω + c • f ω (Y ω)‖ₑ + Θ ω * W ω * ‖Y' ω - Y ω‖ₑ ^ 2), ?_, fun ω => ?_, ?_⟩
  · exact (hDm.mul hρm |>.add (((hΘm.mul hWm).mul (hzm.pow_const 2)))).const_mul _
  · have hfd : ContDiff ℝ 2 (f ω) := (h.contDiff_increment u u' ω).of_le (by norm_num)
    have hrem := strat_enorm_taylor_le hfd (hΘy ω) (Y ω) (Y' ω)
    have hid : (θ * c) • (f ω (Y' ω) - f ω (Y ω)) + (θ * c ^ 2) • fderiv ℝ (f ω) (Y ω)
        (f ω (Y ω)) = (θ * c) • (fderiv ℝ (f ω) (Y ω) (Y' ω - Y ω + c • f ω (Y ω)) +
        (f ω (Y' ω) - f ω (Y ω) - fderiv ℝ (f ω) (Y ω) (Y' ω - Y ω))) := by
      simp only [map_add, map_smul]
      module
    have hθc : ‖θ * c‖ₑ ≤ ENNReal.ofReal (|θ| * B) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcB (abs_nonneg _))
    show ‖(θ * c) • (f ω (Y' ω) - f ω (Y ω)) + (θ * c ^ 2) • fderiv ℝ (f ω) (Y ω)
      (f ω (Y ω))‖ₑ ≤ _
    rw [hid, enorm_smul]
    refine mul_le_mul' (by simpa using hθc) ((enorm_add_le _ _).trans (add_le_add ?_ hrem))
    exact (ContinuousLinearMap.le_opENorm _ _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (f := fun ω => ‖fderiv ℝ (f ω) (Y ω)‖ₑ *
      ‖Y' ω - Y ω + c • f ω (Y ω)‖ₑ) (hDm.mul hρm)]
    have e1 : (r + s) * (A₂ * s ^ 2) + (r + s)⁻¹ * (r ^ 2 * s ^ 2) ≤
        (A₂ + 1) * (s ^ 3 + r * s ^ 2) := by
      have : (r + s)⁻¹ * r ^ 2 ≤ r := by
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hr hs.le]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg s), mul_nonneg hA₂ (pow_nonneg hs.le 3),
        mul_nonneg hr (sq_nonneg s), mul_nonneg hA₂ (mul_nonneg hr (sq_nonneg s))]
    have key : (A₂ + 1) + (1 + CH + (256 + 512 * M) + K) ≤ (A₂ + CH + 513) * (1 + K + M) := by
      nlinarith [mul_nonneg (add_nonneg hA₂ hCH) hK, mul_nonneg (add_nonneg hA₂ hCH) hM]
    calc ENNReal.ofReal (|θ| * B) * (∫⁻ ω, ‖fderiv ℝ (f ω) (Y ω)‖ₑ *
          ‖Y' ω - Y ω + c • f ω (Y ω)‖ₑ ∂P + ∫⁻ ω, Θ ω * W ω * ‖Y' ω - Y ω‖ₑ ^ 2 ∂P)
        ≤ ENNReal.ofReal (|θ| * B) * (ENNReal.ofReal ((A₂ + 1) * (s ^ 3 + r * s ^ 2)) +
          ENNReal.ofReal ((1 + CH + (256 + 512 * M) + K) * s ^ 3)) := by
          gcongr
          · exact hmul.trans (ENNReal.ofReal_le_ofReal e1)
      _ = ENNReal.ofReal ((|θ| * B) * ((A₂ + 1) * (s ^ 3 + r * s ^ 2) +
          (1 + CH + (256 + 512 * M) + K) * s ^ 3)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : 0 ≤ |θ| * B * (s ^ 3 + r * s ^ 2) := by positivity
          have h4 : 0 ≤ |θ| * B * (r * s ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left key h3, mul_nonneg h4 (add_nonneg hA₂ hCH),
            mul_nonneg h4 hK, mul_nonneg h4 hM, mul_nonneg h4 (zero_le_one' ℝ)]

end MatrixChaos
