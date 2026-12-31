module

public import MatrixChaos.Composition.Kunita.Strat.Jac.Field
import MatrixChaos.Composition.Kunita.Strat.Young
import MatrixChaos.Composition.Kunita.Sum.Hessian
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Composition.L2.Freeze
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Kunita.Strat.Step

/-! # One step of the Jacobian Stratonovich correction

For a step `[u, u']` of size `s²` and adapted points `X` (at `u`), `X'` (at `u'`), `z` (at `u`), `z'`
(at `u'`) which follow the Euler scheme up to errors `ρ`, `ρ'`
(`X' - X = -c f(X) + ρ`, `z' - z = -c f'(X) z + ρ'` with `f = V_{u'} - V_u`), the sum
`(c/2) (f'(X') z̄ - f'(X) z̄ + f'(X)(z' - z))`, `z̄ = (z + z')/2`, equals the martingale difference
`-(c²/2) (f''(X)(f(X), z) + f'(X) f'(X) z)` plus a term with a measurable majorant of first moment
`O(s³ + (r + r' + ε) s²)`, where `ε` bounds the second-order Taylor remainder of `f'` between `X`
and `X'` (`sections/01-statements.tex:243-245`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Fourth moments of the jets at an adapted point.** -/
theorem IsFlowDriver.exists_jet_frozen_four (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝓕 u] Y →
      (Measurable (fun ω => ‖V u' ω (Y ω) - V u ω (Y ω)‖ₑ) ∧
        ∫⁻ ω, ‖V u' ω (Y ω) - V u ω (Y ω)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ 2)) ∧
      (Measurable (fun ω => ‖fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)‖ₑ) ∧
        ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) (Y ω)‖ₑ ^ 4 ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ 2)) ∧
      (Measurable (fun ω => ‖fderiv ℝ (fderiv ℝ (fun z => V u' ω z - V u ω z)) (Y ω)‖ₑ) ∧
        ∫⁻ ω, ‖fderiv ℝ (fderiv ℝ (fun z => V u' ω z - V u ω z)) (Y ω)‖ₑ ^ 4 ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ 2)) := by
  obtain ⟨c, hc⟩ := h.moment 4
  refine ⟨max c 0, le_max_right _ _, fun {u u'} hu huu' hu' {Y} hY => ?_⟩
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  have e4 : δ ^ (((4 : ℕ) : ℝ) / 2) = δ ^ 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmom : ∀ n ≤ 3, ∀ y, ∫⁻ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (max c 0 * δ ^ 2) := fun n hn y => by
    obtain ⟨hi, hb⟩ := hc n hn u u' y hu huu' hu'
    refine kunita_lintegral_enorm_pow_le (P := P)
      (X := fun ω => iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y)
      (Y := fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖) (fun ω => le_rfl)
      (fun ω => norm_nonneg _) hi (c := max c 0 * δ ^ 2) ?_
    rw [e4] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hf3 : ∀ ω, ContDiff ℝ 3 fun z => V u' ω z - V u ω z := h.contDiff_increment u u'
  have n0 : ∀ ω y, ‖iteratedFDeriv ℝ 0 (fun z => V u' ω z - V u ω z) y‖ₑ =
      ‖V u' ω y - V u ω y‖ₑ := fun ω y => by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  have n1 : ∀ ω y, ‖iteratedFDeriv ℝ 1 (fun z => V u' ω z - V u ω z) y‖ₑ =
      ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ := fun ω y => by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
  have n2 : ∀ ω y, ‖iteratedFDeriv ℝ 2 (fun z => V u' ω z - V u ω z) y‖ₑ =
      ‖fderiv ℝ (fderiv ℝ (fun z => V u' ω z - V u ω z)) y‖ₑ := fun ω y => by
    rw [← ofReal_norm, ← ofReal_norm, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have b0 := h.enorm_field_bound hu huu' hu' (A := fun ω y => V u' ω y - V u ω y) (m := 4)
    (w := fun _ => ENNReal.ofReal (max c 0 * δ ^ 2)) (fun y => (h.jets_measurable u u' y).1)
    (fun ω => (hf3 ω).continuous) (fun y => by simpa only [n0] using hmom 0 (by norm_num) y) hY
  have b1 := h.enorm_field_bound hu huu' hu' (A := fun ω y => fderiv ℝ (fun z => V u' ω z - V u ω z) y)
    (m := 4) (w := fun _ => ENNReal.ofReal (max c 0 * δ ^ 2))
    (fun y => (h.jets_measurable u u' y).2.1) (fun ω => (hf3 ω).continuous_fderiv (by norm_num))
    (fun y => by simpa only [n1] using hmom 1 (by norm_num) y) hY
  have b2 := h.enorm_field_bound hu huu' hu' (A := fun ω y =>
      fderiv ℝ (fderiv ℝ (fun z => V u' ω z - V u ω z)) y) (m := 4)
    (w := fun _ => ENNReal.ofReal (max c 0 * δ ^ 2)) (fun y => (h.jets_measurable u u' y).2.2)
    (fun ω => ((hf3 ω).fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num))
    (fun y => by simpa only [n2] using hmom 2 (by norm_num) y) hY
  have fin : ∀ {q : Ω → ℝ≥0∞}, (∫⁻ ω, 1 * q ω ∂P ≤ ∫⁻ ω, (1 : ℝ≥0∞) * ENNReal.ofReal (max c 0 * δ ^ 2) ∂P) →
      ∫⁻ ω, q ω ∂P ≤ ENNReal.ofReal (max c 0 * δ ^ 2) := fun {q} hq => by
    simpa using hq
  exact ⟨⟨b0.1, fin (b0.2 1 measurable_const)⟩, ⟨b1.1, fin (b1.2 1 measurable_const)⟩,
    ⟨b2.1, fin (b2.2 1 measurable_const)⟩⟩

/-- The algebra of one step: the correction equals the martingale difference plus small terms. -/
private theorem jac_step_identity (T Ld : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Hd : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (fX z ρ ρ' : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (c / 2) • (T ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) -
        Ld ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) + Ld (ρ' - c • Ld z)) +
      (c ^ 2 / 2) • (Hd fX z + Ld (Ld z)) =
    (c / 2) • ((T - Ld - Hd (ρ - c • fX)) ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) +
      Hd ρ ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) -
      (c / 2) • Hd fX (ρ' - c • Ld z) + Ld ρ') := by
  simp only [map_add, map_sub, map_smul, sub_apply, smul_apply]
  module

omit [IsProbabilityMeasure P] in
/-- `∫⁻ F G` from the second moments, at scale `s` (Young with `σ = r + s`). -/
private theorem jac_young {F G : Ω → ℝ≥0∞} (hF : Measurable F) {s α r : ℝ} (hs : 0 < s)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hFα : ∫⁻ ω, F ω ^ 2 ∂P ≤ ENNReal.ofReal (α * s ^ 2))
    (hG : ∫⁻ ω, G ω ^ 2 ∂P ≤ ENNReal.ofReal (r ^ 2 * s ^ 2)) :
    ∫⁻ ω, F ω * G ω ∂P ≤ ENNReal.ofReal ((α + 1) * (s ^ 3 + r * s ^ 2)) := by
  refine (strat_lintegral_mul_le hF (σ := r + s) (by positivity) (by positivity) (by positivity)
    hFα hG).trans (ENNReal.ofReal_le_ofReal ?_)
  have : (r + s)⁻¹ * r ^ 2 ≤ r := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr hs.le]
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg s), mul_nonneg hα (pow_nonneg hs.le 3),
    mul_nonneg hr (sq_nonneg s), mul_nonneg hα (mul_nonneg hr (sq_nonneg s))]

omit [IsProbabilityMeasure P] in
/-- `∫⁻ (F G)²` from the fourth moments. -/
private theorem jac_sq_mul {F G : Ω → ℝ≥0∞} (hF : Measurable F) {σ a b : ℝ} (hσ : 0 < σ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hFa : ∫⁻ ω, F ω ^ 4 ∂P ≤ ENNReal.ofReal a)
    (hGb : ∫⁻ ω, G ω ^ 4 ∂P ≤ ENNReal.ofReal b) :
    ∫⁻ ω, (F ω * G ω) ^ 2 ∂P ≤ ENNReal.ofReal (σ * a + σ⁻¹ * b) := by
  have := strat_lintegral_mul_le (P := P) (f := fun ω => F ω ^ 2) (g := fun ω => G ω ^ 2)
    (hF.pow_const 2) hσ ha hb (by simpa only [← pow_mul] using hFa) (by simpa only [← pow_mul] using hGb)
  simpa only [mul_pow] using this

/-- The pointwise bound of the non-martingale part of one step. -/
private theorem jac_step_enorm_le (T Ld : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Hd : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (fX z ρ ρ' : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ‖(c / 2) • (T ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) -
        Ld ((1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))) + Ld (ρ' - c • Ld z)) +
      (c ^ 2 / 2) • (Hd fX z + Ld (Ld z))‖ₑ ≤
    ENNReal.ofReal (|c| / 2) * (‖T - Ld - Hd (ρ - c • fX)‖ₑ *
        ‖(1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))‖ₑ +
      ‖Hd‖ₑ * ‖ρ‖ₑ * ‖(1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))‖ₑ +
      ENNReal.ofReal (|c| / 2) * (‖Hd‖ₑ * ‖fX‖ₑ * ‖ρ' - c • Ld z‖ₑ) + ‖Ld‖ₑ * ‖ρ'‖ₑ) := by
  rw [jac_step_identity, enorm_smul]
  have hc : ‖c / 2‖ₑ = ENNReal.ofReal (|c| / 2) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_two]
  rw [hc]
  refine mul_le_mul' le_rfl ?_
  set zb := (1 / 2 : ℝ) • (z + (z + (ρ' - c • Ld z)))
  have h1 : ‖(T - Ld - Hd (ρ - c • fX)) zb‖ₑ ≤ ‖T - Ld - Hd (ρ - c • fX)‖ₑ * ‖zb‖ₑ :=
    ContinuousLinearMap.le_opENorm _ _
  have h2 : ‖Hd ρ zb‖ₑ ≤ ‖Hd‖ₑ * ‖ρ‖ₑ * ‖zb‖ₑ :=
    (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' (ContinuousLinearMap.le_opENorm _ _) le_rfl)
  have h3 : ‖(c / 2) • Hd fX (ρ' - c • Ld z)‖ₑ ≤
      ENNReal.ofReal (|c| / 2) * (‖Hd‖ₑ * ‖fX‖ₑ * ‖ρ' - c • Ld z‖ₑ) := by
    rw [enorm_smul, hc]
    exact mul_le_mul' le_rfl ((ContinuousLinearMap.le_opENorm _ _).trans
      (mul_le_mul' (ContinuousLinearMap.le_opENorm _ _) le_rfl))
  have h4 : ‖Ld ρ'‖ₑ ≤ ‖Ld‖ₑ * ‖ρ'‖ₑ := ContinuousLinearMap.le_opENorm _ _
  calc _ ≤ ‖(T - Ld - Hd (ρ - c • fX)) zb + Hd ρ zb - (c / 2) • Hd fX (ρ' - c • Ld z)‖ₑ + ‖Ld ρ'‖ₑ :=
        enorm_add_le _ _
    _ ≤ (‖(T - Ld - Hd (ρ - c • fX)) zb + Hd ρ zb‖ₑ + ‖(c / 2) • Hd fX (ρ' - c • Ld z)‖ₑ) +
        ‖Ld ρ'‖ₑ := by gcongr; exact enorm_sub_le
    _ ≤ ((‖(T - Ld - Hd (ρ - c • fX)) zb‖ₑ + ‖Hd ρ zb‖ₑ) + ‖(c / 2) • Hd fX (ρ' - c • Ld z)‖ₑ) +
        ‖Ld ρ'‖ₑ := by gcongr; exact enorm_add_le _ _
    _ ≤ _ := by gcongr

/-- The arithmetic of the first moment of the majorant. -/
private theorem jac_arith {s c₄ A₂ K M r r' ε B : ℝ} (hs : 0 < s) (hc₄ : 0 ≤ c₄) (hA₂ : 0 ≤ A₂)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    B / 2 * ((2 + M) * (s ^ 3 + ε * s ^ 2) + (c₄ + M + 1) * (s ^ 3 + r * s ^ 2) +
      B / 2 * ((2 * c₄ + 1 + K) * s ^ 3) + (A₂ + 1) * (s ^ 3 + r' * s ^ 2)) ≤
    (3 * c₄ + A₂ + 5) * (B + B ^ 2) * (1 + K + M) * (s ^ 3 + (r + r' + ε) * s ^ 2) := by
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s ^ 3 + (r + r' + ε) * s ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : s ^ 3 + ε * s ^ 2 ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg hr hs2, mul_nonneg hr' hs2]
  have hQ2 : s ^ 3 + r * s ^ 2 ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg hε hs2, mul_nonneg hr' hs2]
  have hQ4 : s ^ 3 + r' * s ^ 2 ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg hr hs2, mul_nonneg hε hs2]
  have hQ3 : s ^ 3 ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg (add_nonneg (add_nonneg hr hr') hε) hs2]
  rw [← hQ]
  have hS : (2 + M) * (s ^ 3 + ε * s ^ 2) + (c₄ + M + 1) * (s ^ 3 + r * s ^ 2) +
      B / 2 * ((2 * c₄ + 1 + K) * s ^ 3) + (A₂ + 1) * (s ^ 3 + r' * s ^ 2) ≤
      Q * ((c₄ + A₂ + 4 + 2 * M) + B / 2 * (2 * c₄ + 1 + K)) := by
    nlinarith [mul_le_mul_of_nonneg_left hQ1 (by positivity : 0 ≤ 2 + M),
      mul_le_mul_of_nonneg_left hQ2 (by positivity : 0 ≤ c₄ + M + 1),
      mul_le_mul_of_nonneg_left hQ4 (by positivity : 0 ≤ A₂ + 1),
      mul_le_mul_of_nonneg_left hQ3 (by positivity : 0 ≤ B / 2 * (2 * c₄ + 1 + K))]
  have d1 : (c₄ + A₂ + 4 + 2 * M) / 2 ≤ (3 * c₄ + A₂ + 5) * (1 + K + M) := by
    nlinarith [mul_nonneg hc₄ hK, mul_nonneg hA₂ hK, mul_nonneg hc₄ hM, mul_nonneg hA₂ hM]
  have d2 : (2 * c₄ + 1 + K) / 4 ≤ (3 * c₄ + A₂ + 5) * (1 + K + M) := by
    nlinarith [mul_nonneg hc₄ hK, mul_nonneg hA₂ hK, mul_nonneg hc₄ hM, mul_nonneg hA₂ hM]
  have T1 : 0 ≤ B * Q := by positivity
  have T2 : 0 ≤ B ^ 2 * Q := by positivity
  calc _ ≤ B / 2 * (Q * ((c₄ + A₂ + 4 + 2 * M) + B / 2 * (2 * c₄ + 1 + K))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left d1 T1, mul_le_mul_of_nonneg_left d2 T2]

omit [IsProbabilityMeasure P] in
/-- The first moment of the majorant of one step. -/
private theorem jac_step_lintegral_le [IsProbabilityMeasure P]
    {D2 D1 F0 zb dz ρn ρn' gR : Ω → ℝ≥0∞} (hD2m : Measurable D2) (hD1m : Measurable D1)
    (hF0m : Measurable F0) (hzbm : Measurable zb) (hdzm : Measurable dz) (hρm : Measurable ρn)
    (hgRm : Measurable gR) {s c₄ A₂ K M r r' ε B : ℝ} (hs : 0 < s)
    (hc₄ : 0 ≤ c₄) (hA₂ : 0 ≤ A₂) (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hD2 : ∫⁻ ω, D2 ω ^ 4 ∂P ≤ ENNReal.ofReal (c₄ * s ^ 4))
    (hF0 : ∫⁻ ω, F0 ω ^ 4 ∂P ≤ ENNReal.ofReal (c₄ * s ^ 4))
    (hD1 : ∫⁻ ω, D1 ω ^ 2 ∂P ≤ ENNReal.ofReal (A₂ * s ^ 2))
    (hzb : ∫⁻ ω, zb ω ^ 4 ∂P ≤ ENNReal.ofReal M)
    (hdz : ∫⁻ ω, dz ω ^ 4 ∂P ≤ ENNReal.ofReal (K * s ^ 4))
    (hρ : ∫⁻ ω, ρn ω ^ 2 ∂P ≤ ENNReal.ofReal (r ^ 2 * s ^ 2))
    (hρ' : ∫⁻ ω, ρn' ω ^ 2 ∂P ≤ ENNReal.ofReal (r' ^ 2 * s ^ 2))
    (hgR : ∫⁻ ω, gR ω ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 * s ^ 4)) :
    ∫⁻ ω, ENNReal.ofReal (B / 2) * (gR ω * zb ω + D2 ω * ρn ω * zb ω +
        ENNReal.ofReal (B / 2) * (D2 ω * F0 ω * dz ω) + D1 ω * ρn' ω) ∂P ≤
      ENNReal.ofReal ((3 * c₄ + A₂ + 5) * (B + B ^ 2) * (1 + K + M) *
        (s ^ 3 + (r + r' + ε) * s ^ 2)) := by
  have hs2 : 0 < s ^ 2 := by positivity
  -- the term with the Taylor remainder
  have hzb2 : ∫⁻ ω, zb ω ^ 2 ∂P ≤ ENNReal.ofReal ((1 + M) * 1 ^ 2) :=
    strat_lintegral_pow_le (p := 2) (q := 4) (by norm_num) one_pos hM (by simpa using hzb)
  have I1 : ∫⁻ ω, gR ω * zb ω ∂P ≤ ENNReal.ofReal ((2 + M) * (s ^ 3 + ε * s ^ 2)) := by
    refine (strat_lintegral_mul_le hgRm (σ := ((ε + s) * s ^ 2)⁻¹) (α := ε ^ 2 * s ^ 4)
      (β := (1 + M) * 1 ^ 2) (by positivity) (by positivity) (by positivity) hgR hzb2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e1 : ((ε + s) * s ^ 2)⁻¹ * (ε ^ 2 * s ^ 4) ≤ ε * s ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε hs.le, mul_nonneg (mul_nonneg hε hs.le) hs2.le,
        mul_nonneg hε (pow_nonneg hs.le 3)]
    rw [inv_inv]
    nlinarith [mul_nonneg hM (pow_nonneg hs.le 3), mul_nonneg hM (mul_nonneg hε hs2.le),
      pow_nonneg hs.le 3, mul_nonneg hε hs2.le]
  -- the Hessian term
  have I2 : ∫⁻ ω, D2 ω * ρn ω * zb ω ∂P ≤ ENNReal.ofReal ((c₄ + M + 1) * (s ^ 3 + r * s ^ 2)) := by
    have hF := jac_sq_mul hD2m (σ := (s ^ 2)⁻¹) (by positivity) (by positivity) hM hD2 hzb
    have e : (s ^ 2)⁻¹ * (c₄ * s ^ 4) + ((s ^ 2)⁻¹)⁻¹ * M = (c₄ + M) * s ^ 2 := by
      field_simp
    rw [e] at hF
    have := jac_young (F := fun ω => D2 ω * zb ω) (G := ρn) (hD2m.mul hzbm) hs (α := c₄ + M)
      (by positivity) hr hF hρ
    exact le_of_eq_of_le (lintegral_congr fun ω => mul_right_comm _ _ _) this
  -- the cubic term
  have I3 : ∫⁻ ω, D2 ω * F0 ω * dz ω ∂P ≤ ENNReal.ofReal ((2 * c₄ + 1 + K) * s ^ 3) := by
    have hF := jac_sq_mul hD2m (G := F0) (σ := 1) one_pos (by positivity) (by positivity) hD2 hF0
    have hdz2 : ∫⁻ ω, dz ω ^ 2 ∂P ≤ ENNReal.ofReal ((1 + K) * s ^ 2) :=
      strat_lintegral_pow_le (p := 2) (q := 4) (by norm_num) hs hK hdz
    have := strat_lintegral_mul_le (f := fun ω => D2 ω * F0 ω) (g := dz) (hD2m.mul hF0m)
      (σ := s⁻¹) (α := 1 * (c₄ * s ^ 4) + 1⁻¹ * (c₄ * s ^ 4)) (β := (1 + K) * s ^ 2) (inv_pos.2 hs)
      (by positivity) (by positivity) hF hdz2
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
    ring
  have I4 := jac_young hD1m hs hA₂ hr' hD1 hρ'
  -- the sum
  have m1 : Measurable fun ω => gR ω * zb ω := hgRm.mul hzbm
  have m2 : Measurable fun ω => D2 ω * ρn ω * zb ω := (hD2m.mul hρm).mul hzbm
  have m3 : Measurable fun ω => ENNReal.ofReal (B / 2) * (D2 ω * F0 ω * dz ω) :=
    ((hD2m.mul hF0m).mul hdzm).const_mul _
  have m12 : Measurable fun ω => gR ω * zb ω + D2 ω * ρn ω * zb ω := m1.add m2
  have m123 : Measurable fun ω => gR ω * zb ω + D2 ω * ρn ω * zb ω +
      ENNReal.ofReal (B / 2) * (D2 ω * F0 ω * dz ω) := m12.add m3
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m123, lintegral_add_left m12,
    lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hX1 : 0 ≤ (2 + M) * (s ^ 3 + ε * s ^ 2) := by positivity
  have hX2 : 0 ≤ (c₄ + M + 1) * (s ^ 3 + r * s ^ 2) := by positivity
  have hX3 : 0 ≤ (2 * c₄ + 1 + K) * s ^ 3 := by positivity
  have hX4 : 0 ≤ (A₂ + 1) * (s ^ 3 + r' * s ^ 2) := by positivity
  calc ENNReal.ofReal (B / 2) * (∫⁻ ω, gR ω * zb ω ∂P + ∫⁻ ω, D2 ω * ρn ω * zb ω ∂P +
        ENNReal.ofReal (B / 2) * ∫⁻ ω, D2 ω * F0 ω * dz ω ∂P + ∫⁻ ω, D1 ω * ρn' ω ∂P)
      ≤ ENNReal.ofReal (B / 2) * (ENNReal.ofReal ((2 + M) * (s ^ 3 + ε * s ^ 2)) +
        ENNReal.ofReal ((c₄ + M + 1) * (s ^ 3 + r * s ^ 2)) +
        ENNReal.ofReal (B / 2) * ENNReal.ofReal ((2 * c₄ + 1 + K) * s ^ 3) +
        ENNReal.ofReal ((A₂ + 1) * (s ^ 3 + r' * s ^ 2))) := by gcongr
    _ = ENNReal.ofReal (B / 2 * ((2 + M) * (s ^ 3 + ε * s ^ 2) +
        (c₄ + M + 1) * (s ^ 3 + r * s ^ 2) + B / 2 * ((2 * c₄ + 1 + K) * s ^ 3) +
        (A₂ + 1) * (s ^ 3 + r' * s ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hX1 hX2,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hX4, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact jac_arith hs hc₄ hA₂ hK hM hr hr' hε hB

/-- The norm of the average is bounded by the maximum, in fourth moment. -/
private theorem jac_avg_pow_four_le (z z' : EuclideanSpace ℝ (Fin d)) :
    ‖(1 / 2 : ℝ) • (z + z')‖ₑ ^ 4 ≤ ‖z‖ₑ ^ 4 + ‖z'‖ₑ ^ 4 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖(1 / 2 : ℝ) • (z + z')‖ ≤ max ‖z‖ ‖z'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le z z'
    have := le_max_left ‖z‖ ‖z'‖
    have := le_max_right ‖z‖ ‖z'‖
    linarith
  calc _ ≤ max ‖z‖ ‖z'‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    _ ≤ _ := by
      rcases max_cases ‖z‖ ‖z'‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        nlinarith [pow_nonneg (norm_nonneg z) 4, pow_nonneg (norm_nonneg z') 4]

/-- **A majorant of the non-martingale part of one step of the Jacobian correction.** -/
theorem IsFlowDriver.exists_jac_step_majorant (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u u' : ℝ≥0} {s : ℝ}, s₀ ≤ u → u ≤ u' → u' ≤ Λ → 0 < s →
      s ^ 2 = ((u' - u : ℝ≥0) : ℝ) → ∀ {c B K M r r' ε : ℝ}, |c| ≤ B → 0 ≤ K → 0 ≤ M → 0 ≤ r →
      0 ≤ r' → 0 ≤ ε → ∀ {X X' z z' : Ω → EuclideanSpace ℝ (Fin d)} {gR : Ω → ℝ≥0∞},
      Measurable[𝓕 u] X → Measurable[𝓕 u'] X' → Measurable[𝓕 u] z → Measurable[𝓕 u'] z' →
      Measurable gR →
      ∫⁻ ω, ‖X' ω - X ω + c • (V u' ω (X ω) - V u ω (X ω))‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (r ^ 2 * s ^ 2) →
      ∫⁻ ω, ‖z' ω - z ω + c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r' ^ 2 * s ^ 2) →
      ∫⁻ ω, ‖z' ω - z ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * s ^ 4) →
      ∫⁻ ω, ‖z ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal M → ∫⁻ ω, ‖z' ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal M →
      (∀ ω, ‖fderiv ℝ (fun y => V u' ω y - V u ω y) (X' ω) - fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) -
        fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω) (X' ω - X ω)‖ₑ ≤ gR ω) →
      ∫⁻ ω, gR ω ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 * s ^ 4) →
      ∃ g : Ω → ℝ≥0∞, Measurable g ∧
        (∀ ω, ‖(c / 2) • (fderiv ℝ (fun y => V u' ω y - V u ω y) (X' ω) ((1 / 2 : ℝ) • (z ω + z' ω)) -
          fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) ((1 / 2 : ℝ) • (z ω + z' ω)) +
          fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z' ω - z ω)) +
          (c ^ 2 / 2) • jacDrift (fun y => V u' ω y - V u ω y) (X ω) (z ω)‖ₑ ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal (C * (B + B ^ 2) * (1 + K + M) *
          (s ^ 3 + (r + r' + ε) * s ^ 2)) := by
  obtain ⟨c₄, hc₄, hfr⟩ := h.exists_jet_frozen_four
  obtain ⟨A₂, hA₂, hder⟩ := h.exists_lintegral_fderiv_sq_le
  refine ⟨2 * (3 * c₄ + A₂ + 5), by positivity, fun {u u'} {s} hu huu' hu' hs hss {c B K M r r' ε} hcB
    hK hM hr hr' hε {X X' z z' gR} hX hX' hz hz' hgR hρ hρ' hZ hz4 hz'4 hR hRm => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans hcB
  have hδ : ((u' - u : ℝ≥0) : ℝ) = s ^ 2 := hss.symm
  have hXm : Measurable X := hX.mono (h.le u) le_rfl
  have hX'm : Measurable X' := hX'.mono (h.le u') le_rfl
  have hzm : Measurable z := hz.mono (h.le u) le_rfl
  have hz'm : Measurable z' := hz'.mono (h.le u') le_rfl
  obtain ⟨⟨hF0m, hF0⟩, ⟨hD1m, hD1⟩, ⟨hD2m, hD2⟩⟩ := hfr hu huu' hu' hX
  obtain ⟨hD1m', hD1s⟩ := hder hu huu' hu' hX
  rw [hδ] at hF0 hD1 hD2 hD1s
  have hfX : Measurable fun ω => V u' ω (X ω) - V u ω (X ω) :=
    (h.measurable_increment_comp hu huu' hu' (hX.mono (h.mono u u' hu huu') le_rfl)).mono
      (h.le u') le_rfl
  have hs4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  rw [hs4] at hF0 hD2
  have hzb4 : ∫⁻ ω, ‖(1 / 2 : ℝ) • (z ω + z' ω)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (2 * M) := by
    refine (lintegral_mono fun ω => jac_avg_pow_four_le (z ω) (z' ω)).trans ?_
    rw [lintegral_add_left (hzm.enorm.pow_const 4), two_mul, ENNReal.ofReal_add hM hM]
    exact add_le_add hz4 hz'4
  have mzb : Measurable fun ω => ‖(1 / 2 : ℝ) • (z ω + z' ω)‖ₑ :=
    ((hzm.add hz'm).const_smul (1 / 2 : ℝ)).enorm
  have mdz : Measurable fun ω => ‖z' ω - z ω‖ₑ := (hz'm.sub hzm).enorm
  have mρ : Measurable fun ω => ‖X' ω - X ω + c • (V u' ω (X ω) - V u ω (X ω))‖ₑ :=
    ((hX'm.sub hXm).add (hfX.const_smul c)).enorm
  have hint := jac_step_lintegral_le (P := P) (hD2m := hD2m) (hD1m := hD1m) (hF0m := hF0m)
    (hzbm := mzb) (hdzm := mdz) (hρm := mρ) (hgRm := hgR) hs hc₄ hA₂ hK (by positivity) hr hr' hε hB
    hD2 hF0 hD1s hzb4 hZ hρ hρ' hRm
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hD1' : Measurable fun ω => fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) :=
    (measurable_fderiv_comp (fun ω => (h.contDiff_increment u u' ω).of_le (by norm_num)) hfm
      hXm).measurable
  have mρ' : Measurable fun ω => ‖z' ω - z ω + c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω)‖ₑ :=
    ((hz'm.sub hzm).add (((continuous_fst.clm_apply continuous_snd).measurable.comp
      (hD1'.prodMk hzm)).const_smul c)).enorm
  refine ⟨fun ω => ENNReal.ofReal (B / 2) * (gR ω * ‖(1 / 2 : ℝ) • (z ω + z' ω)‖ₑ +
    ‖fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω)‖ₑ *
      ‖X' ω - X ω + c • (V u' ω (X ω) - V u ω (X ω))‖ₑ * ‖(1 / 2 : ℝ) • (z ω + z' ω)‖ₑ +
    ENNReal.ofReal (B / 2) * (‖fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω)‖ₑ *
      ‖V u' ω (X ω) - V u ω (X ω)‖ₑ * ‖z' ω - z ω‖ₑ) +
    ‖fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω)‖ₑ *
      ‖z' ω - z ω + c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω)‖ₑ), ?_, fun ω => ?_,
    hint.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact (((hgR.mul mzb).add ((hD2m.mul mρ).mul mzb)).add (((hD2m.mul hF0m).mul mdz).const_mul _)).add
      (hD1m.mul mρ') |>.const_mul _
  · have key := jac_step_enorm_le (fderiv ℝ (fun y => V u' ω y - V u ω y) (X' ω))
      (fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω))
      (fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω))
      (V u' ω (X ω) - V u ω (X ω)) (z ω)
      (X' ω - X ω + c • (V u' ω (X ω) - V u ω (X ω)))
      (z' ω - z ω + c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω)) c
    have e2 : z' ω - z ω + c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω) -
        c • fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω) = z' ω - z ω := by abel
    have e3 : X' ω - X ω + c • (V u' ω (X ω) - V u ω (X ω)) - c • (V u' ω (X ω) - V u ω (X ω)) =
        X' ω - X ω := by abel
    rw [e2, e3, add_sub_cancel] at key
    have hjd : jacDrift (fun y => V u' ω y - V u ω y) (X ω) (z ω) =
        fderiv ℝ (fderiv ℝ (fun y => V u' ω y - V u ω y)) (X ω) (V u' ω (X ω) - V u ω (X ω)) (z ω) +
        fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω)
          (fderiv ℝ (fun y => V u' ω y - V u ω y) (X ω) (z ω)) := rfl
    rw [hjd]
    have hc : ENNReal.ofReal (|c| / 2) ≤ ENNReal.ofReal (B / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact key.trans (mul_le_mul' hc (add_le_add (add_le_add (add_le_add
      (mul_le_mul' (hR ω) le_rfl) le_rfl) (mul_le_mul' hc le_rfl)) le_rfl))
  · have hQ : 0 ≤ s ^ 3 + (r + r' + ε) * s ^ 2 := by positivity
    have hC : 0 ≤ (3 * c₄ + A₂ + 5) * (B + B ^ 2) * (s ^ 3 + (r + r' + ε) * s ^ 2) := by positivity
    nlinarith [mul_nonneg hC hM]

end MatrixChaos
