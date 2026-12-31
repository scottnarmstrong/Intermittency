module

public import MatrixChaos.Composition.BackInv.Step.Defs
public import MatrixChaos.Composition.BackInv.Step.Fixed
public import MatrixChaos.Composition.Instance.Driver
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-! # One-step error of the Euler schemes: fixed point

`IsCompNoise.integral_norm_backInvStep_rpow_le`: `E ‖e_j(z)‖^p ≤ C δ^p` and
`IsCompNoise.norm_integral_backInvStep_le`: `‖E e_j(z)‖ ≤ C δ^{3/2}`, with `δ = (t - s)/N`, uniformly
in `N ≥ 1`, `j < N` and the point `z`. They apply `IsFlowDriver.exists_lintegral_stepErr_pow_le` and
`IsFlowDriver.exists_norm_integral_stepErr_le` to the time-reversed driver (`isFlowDriver_rev`) with
`[u, u'] = [t - t_{j+1}, t - t_j]`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem euler_step_times {s t : ℝ≥0} (hst : s ≤ t) {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    s + j * (t - s) / N ≤ s + (j + 1) * (t - s) / N ∧ s + (j + 1) * (t - s) / N ≤ t ∧
      (s + (j + 1) * (t - s) / N) - (s + j * (t - s) / N) = (t - s) / N := by
  have hN' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  have e : s + (j + 1) * (t - s) / N = (s + j * (t - s) / N) + (t - s) / N := by
    rw [add_assoc, ← add_div]; congr 2; ring
  refine ⟨by rw [e]; exact le_self_add, ?_, by rw [e, add_tsub_cancel_left]⟩
  calc s + (j + 1) * (t - s) / N ≤ s + (t - s) := by
        gcongr
        rw [div_le_iff₀ (pos_of_ne_zero hN')]
        rw [mul_comm (t - s)]
        gcongr
        exact_mod_cast hj
    _ = t := add_tsub_cancel_of_le hst

/-- From the `∫⁻` moment bound of a random vector to integrability and the Bochner bound. -/
theorem integrable_integral_norm_pow_le {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {p : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal c) :
    Integrable (fun ω => ‖X ω‖ ^ p) P ∧ ∫ ω, ‖X ω‖ ^ p ∂P ≤ c := by
  have hi : Integrable (fun ω => ‖X ω‖ ^ p) P := by
    refine ⟨(hX.norm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (h.trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_congr fun ω => by simp [enorm_pow]
  refine ⟨hi, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff hc, this]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem backInv_exists_sqrt_bound {g : ℝ≥0 → ℝ} (hg : Continuous g) (s t : ℝ≥0) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc s t, |Real.sqrt (g x)| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x => Real.sqrt (g x)) (Real.continuous_sqrt.comp hg).continuousOn
  exact ⟨B, fun x hx => by simpa using hB x hx⟩

omit mΩ in
/-- The increment of the time-reversed noise on `[t - b, t - a]` is `W_b - W_a`. -/
theorem revNoise_increment {t a b : ℝ≥0} (ha : a ≤ t) (hb : b ≤ t)
    (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    revNoise W t (t - a) ω y - revNoise W t (t - b) ω y = W b ω y - W a ω y := by
  simp only [revNoise, tsub_tsub_cancel_of_le ha, tsub_tsub_cancel_of_le hb]
  abel

/-- **Fixed point, `p`-th moment.** `E ‖e_j(z)‖^p ≤ C δ^p`, `δ = (t - s)/N`, uniformly in the grid size
`N`, the index `j < N` and the point `z`. -/
theorem IsCompNoise.integral_norm_backInvStep_rpow_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 0 < N → j < N → ∀ z : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖backInvStep W g s t N j ω z‖ ^ p) P ∧
      ∫ ω, ‖backInvStep W g s t N j ω z‖ ^ p ∂P ≤ C * (((t - s : ℝ≥0) : ℝ) / N) ^ p := by
  obtain ⟨B, hB⟩ := backInv_exists_sqrt_bound hg s t
  have hdr := hW.isFlowDriver_rev hd hQ t
  obtain ⟨C, hC0, hC⟩ := hdr.exists_lintegral_stepErr_pow_le B hp
  refine ⟨C, hC0, fun N j hN hj z => ?_⟩
  obtain ⟨hab, hbt, hba⟩ := euler_step_times hst hN hj
  have hat : s + j * (t - s) / N ≤ t := hab.trans hbt
  have key := hC (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) zero_le
    (tsub_le_tsub_left hab t) tsub_le_self _ (hB _ ⟨le_self_add, hat⟩) z
  simp only [revNoise_increment hat hbt, tsub_tsub_tsub_cancel_left hbt, hba] at key
  simp only [← backInvStep_eq_stepErr] at key
  have hmeas : Measurable fun ω => backInvStep W g s t N j ω z := by
    simp only [backInvStep_eq_stepErr]
    simpa [revNoise_increment hat hbt] using hdr.measurable_stepErr
      (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) (Real.sqrt (g (s + j * (t - s) / N))) z
  rw [NNReal.coe_div, NNReal.coe_natCast] at key
  exact integrable_integral_norm_pow_le hmeas (by positivity) key

/-- **Fixed point, mean.** `‖E e_j(z)‖ ≤ C δ^{3/2}`, `δ = (t - s)/N`, uniformly in `N`, `j < N` and the
point `z` (the first-order terms cancel by divergence-freeness), and `e_j(z)` is integrable. -/
theorem IsCompNoise.norm_integral_backInvStep_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 0 < N → j < N → ∀ z : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => backInvStep W g s t N j ω z) P ∧
      ‖∫ ω, backInvStep W g s t N j ω z ∂P‖ ≤ C * (((t - s : ℝ≥0) : ℝ) / N) ^ ((3 : ℝ) / 2) := by
  obtain ⟨B, hB⟩ := backInv_exists_sqrt_bound hg s t
  have hdr := hW.isFlowDriver_rev hd hQ t
  obtain ⟨C, hC0, hC⟩ := hdr.exists_norm_integral_stepErr_le B
  refine ⟨C, hC0, fun N j hN hj z => ?_⟩
  obtain ⟨hab, hbt, hba⟩ := euler_step_times hst hN hj
  have hat : s + j * (t - s) / N ≤ t := hab.trans hbt
  have key := hC (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) zero_le
    (tsub_le_tsub_left hab t) tsub_le_self _ (hB _ ⟨le_self_add, hat⟩) z
  simp only [revNoise_increment hat hbt, tsub_tsub_tsub_cancel_left hbt, hba] at key
  simp only [← backInvStep_eq_stepErr] at key
  rwa [NNReal.coe_div, NNReal.coe_natCast] at key

end MatrixChaos
