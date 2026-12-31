module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional Chebyshev argument for Theorem 4.6(ii) (10:58–59): if the rescaled conditional
second moments of `Z_n - W_s` tend to `V_s` and `V_s → 0`, then `r_n Z_n → 0` in probability. -/

public section

open MeasureTheory Filter Topology

namespace MatrixChaos.Noise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem noiseZero_integrable_min {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : 0 ≤ᵐ[P] f) : Integrable (fun ω => min 1 (f ω)) P := by
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_const.inf hf) ?_
  filter_upwards [h0] with ω hω
  rw [Real.norm_of_nonneg (le_min zero_le_one hω)]
  exact min_le_left _ _

/-- Chebyshev's inequality given a sub-σ-algebra `m`, truncated at one and integrated. -/
private theorem noiseZero_measureReal_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {D : Ω → ℝ}
    (hD : MemLp D 2 P) {a δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ ‖a * D ω‖} ≤
      ∫ ω, min 1 ((δ ^ 2)⁻¹ * a ^ 2 * (P[fun ω' => D ω' ^ 2 | m]) ω) ∂P := by
  set b := (δ ^ 2)⁻¹ * a ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hD2 : Integrable (fun ω => D ω ^ 2) P := hD.integrable_sq
  have hbD0 : 0 ≤ᵐ[P] fun ω => b * D ω ^ 2 := .of_forall fun ω => mul_nonneg hb0 (sq_nonneg _)
  have hf : Integrable (fun ω => min 1 (b * D ω ^ 2)) P :=
    noiseZero_integrable_min (hD2.const_mul b).aestronglyMeasurable hbD0
  have hc0 : 0 ≤ᵐ[P] P[fun ω' => D ω' ^ 2 | m] :=
    condExp_nonneg (.of_forall fun ω => sq_nonneg _)
  have hg : Integrable (fun ω => min 1 (b * (P[fun ω' => D ω' ^ 2 | m]) ω)) P :=
    noiseZero_integrable_min (integrable_condExp.const_mul b).aestronglyMeasurable
      (by filter_upwards [hc0] with ω hω using mul_nonneg hb0 hω)
  have h1 : P.real {ω | δ ≤ ‖a * D ω‖} ≤ ∫ ω, min 1 (b * D ω ^ 2) ∂P := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω => min 1 (b * D ω ^ 2))
      (by filter_upwards [hbD0] with ω hω using le_min zero_le_one hω) hf 1
    rw [one_mul] at hmarkov
    have hsub : {ω | δ ≤ ‖a * D ω‖} ⊆ {ω | 1 ≤ min 1 (b * D ω ^ 2)} := by
      intro ω (hω : δ ≤ ‖a * D ω‖)
      change (1 : ℝ) ≤ min 1 (b * D ω ^ 2)
      refine le_min le_rfl ?_
      have h := pow_le_pow_left₀ hδ.le hω 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at h
      rw [hb, mul_assoc]
      exact (le_inv_mul_iff₀ (by positivity)).2 (by rwa [mul_one])
    exact (measureReal_mono hsub).trans hmarkov
  have h2 : P[fun ω => min 1 (b * D ω ^ 2) | m] ≤ᵐ[P]
      fun ω => min 1 (b * (P[fun ω' => D ω' ^ 2 | m]) ω) := by
    have hone := condExp_mono (m := m) hf (integrable_const (1 : ℝ))
      (.of_forall fun ω => min_le_left _ _)
    have hsq := condExp_mono (m := m) hf (hD2.const_mul b)
      (.of_forall fun ω => min_le_right _ _)
    have hsmul := condExp_smul (μ := P) b (fun ω => D ω ^ 2) m
    rw [condExp_const hm] at hone
    filter_upwards [hone, hsq, hsmul] with ω h1 h2 h3
    exact le_min h1 (h2.trans_eq h3)
  refine h1.trans ?_
  rw [← integral_condExp hm]
  exact integral_mono_ae integrable_condExp hg h2

/-- If, for each `s`, `r_n² E[(Z_n - W_s)² | m_s] → V_s` almost surely as `n → ∞`, `r_n → 0`, and
`V_s → 0` almost surely, then `r_n Z_n → 0` in probability. -/
theorem noiseZero_tendstoInMeasure {m : ℕ → MeasurableSpace Ω} (hm : ∀ s, m s ≤ mΩ)
    {Z W V : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : ∀ s, MemLp (W s) 2 P)
    (hlim : ∀ s, ∀ᵐ ω ∂P, Tendsto
      (fun n => r n ^ 2 * (P[fun ω' => (Z n ω' - W s ω') ^ 2 | m s]) ω) atTop (𝓝 (V s ω)))
    (hV : ∀ᵐ ω ∂P, Tendsto (fun s => V s ω) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => r n * Z n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  simp only [Pi.zero_apply, sub_zero]
  set c := ((δ / 2) ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hmin : Continuous fun x : ℝ => min 1 (c * x) := by fun_prop
  have hnn (s n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ r n ^ 2 * (P[fun ω' => (Z n ω' - W s ω') ^ 2 | m s]) ω := by
    filter_upwards [condExp_nonneg (μ := P) (m := m s)
      (f := fun ω' => (Z n ω' - W s ω') ^ 2) (.of_forall fun ω => sq_nonneg _)] with ω hω
    exact mul_nonneg (sq_nonneg _) hω
  have hmeas (s n : ℕ) : AEStronglyMeasurable
      (fun ω => r n ^ 2 * (P[fun ω' => (Z n ω' - W s ω') ^ 2 | m s]) ω) P :=
    (integrable_condExp.const_mul _).aestronglyMeasurable
  have hVm (s : ℕ) : AEStronglyMeasurable (V s) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (hmeas s) (hlim s)
  have hV0 (s : ℕ) : ∀ᵐ ω ∂P, 0 ≤ V s ω := by
    filter_upwards [hlim s, ae_all_iff.2 (hnn s)] with ω h h0
    exact ge_of_tendsto' h h0
  have hbound {x : ℝ} (hx : 0 ≤ x) : ‖min 1 (c * x)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hc0 hx))]
    exact min_le_left _ _
  have hJ : Tendsto (fun s => ∫ ω, min 1 (c * V s ω) ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
      (F := fun s ω => min 1 (c * V s ω)) (f := fun _ => 0)
      (fun s => hmin.comp_aestronglyMeasurable (hVm s)) (integrable_const _)
      (fun s => by filter_upwards [hV0 s] with ω hω using hbound hω)
      (by
        filter_upwards [hV] with ω hω
        have h0 := (hmin.tendsto 0).comp hω
        simpa [Function.comp_def] using h0)
    simpa using h
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨s, hs⟩ := (hJ.eventually_lt_const (half_pos hε)).exists
  have hI : Tendsto (fun n => ∫ ω, min 1
      (c * (r n ^ 2 * (P[fun ω' => (Z n ω' - W s ω') ^ 2 | m s]) ω)) ∂P) atTop
      (𝓝 (∫ ω, min 1 (c * V s ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => hmin.comp_aestronglyMeasurable (hmeas s n)) (integrable_const _)
      (fun n => by filter_upwards [hnn s n] with ω hω using hbound hω)
      (by filter_upwards [hlim s] with ω hω using (hmin.tendsto _).comp hω)
  have hR : Tendsto (fun n => P.real {ω | δ / 2 ≤ ‖r n * W s ω‖}) atTop (𝓝 0) := by
    have h : TendstoInMeasure P (fun n ω => r n * W s ω) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => (hW s).aestronglyMeasurable.const_mul (r n))
        (.of_forall fun ω => by simpa using hr.mul_const (W s ω))
    simpa using tendstoInMeasure_iff_measureReal_norm.1 h (δ / 2) (half_pos hδ)
  filter_upwards [hI.eventually_lt_const hs, hR.eventually_lt_const (half_pos hε)] with n h1 h2
  have hsub : {ω | δ ≤ ‖r n * Z n ω‖} ⊆
      {ω | δ / 2 ≤ ‖r n * (Z n ω - W s ω)‖} ∪ {ω | δ / 2 ≤ ‖r n * W s ω‖} := by
    intro ω (hω : δ ≤ ‖r n * Z n ω‖)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    have := norm_add_le (r n * (Z n ω - W s ω)) (r n * W s ω)
    rw [← mul_add, sub_add_cancel] at this
    linarith [h.1, h.2]
  have hB := noiseZero_measureReal_le (P := P) (hm s) (D := fun ω => Z n ω - W s ω)
    ((hZ n).sub (hW s)) (a := r n) (half_pos hδ)
  rw [← hc] at hB
  simp only [mul_assoc] at hB
  linarith [(measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)]

end MatrixChaos.Noise
