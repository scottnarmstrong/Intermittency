module

public import MatrixChaos.Composition.BackInv.Dep.Moments
public import MatrixChaos.Composition.BackInv.Dep.Taylor
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Smooth.Limits.Taylor

/-! # The Taylor remainder of an Euler composition at random points

For `h : IsFlowDriverK k` with `2 ≤ k`, random `Z` and `e` with moments of order `4(d+3)` and
`‖e‖_{L⁴} ≤ ε`: `E ‖φ^π(Z + e) - φ^π(Z) - Dφ^π(Z) e‖ ≤ C (1 + K) ε²`. The proof is the deterministic
bound `M ‖e‖²` with `M = sup_{B(0, |Z| + |e|)} ‖D²φ^π‖` (`Taylor.lean`), the random-ball majorant `H`
of `M²` (`Moments.lean`), and `M ‖e‖² ≤ θ M² + ‖e‖⁴ / θ` with `θ = ε² / C_H`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem taylor_ennreal_le {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 ≤ h) :
    Real.sqrt h * a ^ 2 ≤ θ * h + θ⁻¹ * a ^ 4 := by
  have hs := Real.sq_sqrt hh
  set u := Real.sqrt h
  have hu : 0 ≤ u := Real.sqrt_nonneg h
  have : u * a ^ 2 ≤ θ * u ^ 2 + θ⁻¹ * (a ^ 2) ^ 2 := by
    have h1 := sq_nonneg (θ * u - a ^ 2)
    have h2 : θ⁻¹ * (θ * u - a ^ 2) ^ 2 = θ * u ^ 2 - 2 * u * a ^ 2 + θ⁻¹ * (a ^ 2) ^ 2 := by
      field_simp
      ring
    have h3 := mul_nonneg (inv_nonneg.2 hθ.le) h1
    nlinarith [mul_nonneg hu (sq_nonneg a)]
  rw [← hs]
  convert this using 2
  ring

/-- **Taylor remainder of the Euler composition at random points.** -/
theorem IsFlowDriverK.exists_integral_norm_taylor_remainder_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (hk : 2 ≤ k) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ (Z e : Ω → EuclideanSpace ℝ (Fin d)) {K ε : ℝ}, Measurable Z → Measurable e → 0 ≤ K →
      0 < ε → (∫⁻ ω, ‖Z ω‖ₑ ^ (4 * (d + 3)) ∂P) ≤ ENNReal.ofReal K →
      (∫⁻ ω, ‖e ω‖ₑ ^ (4 * (d + 3)) ∂P) ≤ ENNReal.ofReal K →
      (∫⁻ ω, ‖e ω‖ₑ ^ 4 ∂P) ≤ ENNReal.ofReal (ε ^ 4) →
      Integrable (fun ω => ‖flowEuler V b π ω (Z ω + e ω) - flowEuler V b π ω (Z ω) -
        fderiv ℝ (flowEuler V b π ω) (Z ω) (e ω)‖) P ∧
      ∫ ω, ‖flowEuler V b π ω (Z ω + e ω) - flowEuler V b π ω (Z ω) -
        fderiv ℝ (flowEuler V b π ω) (Z ω) (e ω)‖ ∂P ≤ C * (1 + K) * ε ^ 2 := by
  obtain ⟨C₂, hC₂, hmaj⟩ := h.exists_measurable_majorant_iteratedFDeriv_randomBall B
    (i := 2) (by norm_num) hk 2
  set m := 4 * (d + 3) with hm
  have hm2 : 4 * (2 + d + 1) = m := by rw [hm]; ring
  refine ⟨2 + 2 ^ (m + 1) * C₂, by positivity, fun b hb π hπ hmem Z e K ε hZ he hK0 hε hKZ hKe hKε => ?_⟩
  -- the radius `R = |Z| + |e|`
  set R : Ω → ℝ := fun ω => ‖Z ω‖ + ‖e ω‖ with hR
  have hRm : Measurable R := hZ.norm.add he.norm
  set KR : ℝ := 2 ^ m * (K + K) with hKRdef
  have hKR0 : 0 ≤ KR := by positivity
  have hpow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
    rcases le_total x y with hxy | hxy
    · calc _ ≤ (2 * y) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ m * y ^ m := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx m]) (by positivity)
    · calc _ ≤ (2 * x) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ m * x ^ m := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hy m]) (by positivity)
  have hKR : (∫⁻ ω, ‖R ω‖ₑ ^ (4 * (2 + d + 1)) ∂P) ≤ ENNReal.ofReal KR := by
    rw [hm2]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ m) * (‖Z ω‖ₑ ^ m + ‖e ω‖ₑ ^ m) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity)]
          refine (ENNReal.ofReal_le_ofReal (hpow _ _ (norm_nonneg _) (norm_nonneg _))).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
            ofReal_norm]
      _ = ENNReal.ofReal (2 ^ m) * ((∫⁻ ω, ‖Z ω‖ₑ ^ m ∂P) + ∫⁻ ω, ‖e ω‖ₑ ^ m ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (hZ.enorm.pow_const _)]
      _ ≤ ENNReal.ofReal (2 ^ m) * (ENNReal.ofReal K + ENNReal.ofReal K) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add hK0 hK0, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨H, hHm, hH, hHint⟩ := hmaj b hb π hπ hmem R hRm hKR0 hKR
  set Cb : ℝ := C₂ * (1 + KR) + 1 with hCb
  have hCb0 : 0 < Cb := by positivity
  set θ : ℝ := ε ^ 2 / Cb with hθ
  have hθ0 : 0 < θ := by positivity
  set F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ω => flowEuler V b π ω
    with hF
  set X : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
    F ω (Z ω + e ω) - F ω (Z ω) - fderiv ℝ (F ω) (Z ω) (e ω) with hX
  have hF2 (ω : Ω) : ContDiff ℝ 2 (F ω) :=
    (contDiff_flowEuler h.smooth_k π ω).of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hpt (ω : Ω) : ENNReal.ofReal ‖X ω‖ ≤
      ENNReal.ofReal θ * H ω + ENNReal.ofReal θ⁻¹ * ‖e ω‖ₑ ^ 4 := by
    by_cases hHt : H ω = ⊤
    · rw [hHt, ENNReal.mul_top (by simpa using hθ0)]; simp
    set M := Real.sqrt (H ω).toReal
    have hM : ∀ y, ‖y‖ ≤ R ω → ‖iteratedFDeriv ℝ 2 (F ω) y‖ ≤ M := by
      intro y hy
      have h1 := (le_iSup (fun z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω) =>
        ‖iteratedFDeriv ℝ 2 (F ω) z‖ₑ ^ 2) ⟨y, by simpa using hy⟩).trans (hH ω)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_le_iff_le_toReal hHt] at h1
      exact Real.le_sqrt_of_sq_le h1
    have h2 := norm_taylor_remainder_le_of_iteratedFDeriv_two (hF2 ω) (z := Z ω) (e := e ω)
      (R := R ω) (M := M) le_rfl hM
    have h3 := taylor_ennreal_le hθ0 (ENNReal.toReal_nonneg (a := H ω)) (a := ‖e ω‖)
    calc _ ≤ ENNReal.ofReal (θ * (H ω).toReal + θ⁻¹ * ‖e ω‖ ^ 4) :=
          ENNReal.ofReal_le_ofReal (h2.trans h3)
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hθ0.le,
            ENNReal.ofReal_toReal hHt, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hFm : ∀ y, StronglyMeasurable fun ω => F ω y := fun y =>
    (((measurable_flowEuler (fun u ω => (h.smooth u ω).continuous)
      (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))).comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable)
  have hFj (Y : Ω → EuclideanSpace ℝ (Fin d)) (hY : Measurable Y) :
      Measurable fun ω => F ω (Y ω) :=
    (measurable_flowEuler (fun u ω => (h.smooth u ω).continuous)
      (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))).comp
      (measurable_id.prodMk hY)
  have hXm : AEStronglyMeasurable X P :=
    (((hFj _ (hZ.add he)).sub (hFj _ hZ)).aestronglyMeasurable).sub
      (ContinuousLinearMap.aestronglyMeasurable_comp₂
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
        (measurable_fderiv_comp (fun ω => (hF2 ω).of_le (by norm_num)) hFm hZ).aestronglyMeasurable
        he.aestronglyMeasurable)
  have hint : (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 1) ∂P) ≤
      ENNReal.ofReal ((2 + 2 ^ (m + 1) * C₂) * (1 + K) * ε ^ 2) := by
    simp only [pow_one]
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal θ * H ω + ENNReal.ofReal θ⁻¹ * ‖e ω‖ₑ ^ 4) ∂P :=
          lintegral_mono hpt
      _ = ENNReal.ofReal θ * ∫⁻ ω, H ω ∂P + ENNReal.ofReal θ⁻¹ * ∫⁻ ω, ‖e ω‖ₑ ^ 4 ∂P := by
          rw [lintegral_add_left (hHm.const_mul _), lintegral_const_mul _ hHm,
            lintegral_const_mul _ (he.enorm.pow_const _)]
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (C₂ * (1 + KR)) +
            ENNReal.ofReal θ⁻¹ * ENNReal.ofReal (ε ^ 4) := by gcongr
      _ = ENNReal.ofReal (θ * (C₂ * (1 + KR)) + θ⁻¹ * ε ^ 4) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hθ0.le,
            ENNReal.ofReal_mul (inv_nonneg.2 hθ0.le)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : θ * (C₂ * (1 + KR)) ≤ ε ^ 2 := by
            rw [hθ, div_mul_eq_mul_div, div_le_iff₀ hCb0]
            nlinarith [sq_nonneg ε]
          have e2 : θ⁻¹ * ε ^ 4 = Cb * ε ^ 2 := by rw [hθ]; field_simp
          have e3 : C₂ * (1 + KR) ≤ 2 ^ (m + 1) * C₂ * (1 + K) := by
            rw [hKRdef]
            have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            nlinarith [mul_nonneg hC₂ (sub_nonneg.2 this),
              mul_nonneg hC₂ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)]
          rw [e2]
          nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (sub_nonneg.2 e3), mul_nonneg (sq_nonneg ε) hK0]
  have := integrable_integral_pow_le_of_lintegral_le hXm (q := 1) (by positivity) hint
  simpa only [pow_one] using this

end MatrixChaos
