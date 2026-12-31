module

public import MatrixChaos.Composition.BackInv.Dep.RandomBall
public import MatrixChaos.Composition.Smooth.Limits.Iterate
import MatrixChaos.Composition.Smooth.Moments.Jets

/-! # Derivatives of an Euler composition on a random ball

For a flow driver `IsFlowDriverK k` and `1 ≤ i ≤ k`, the supremum of `‖D^iφ^π‖` over the ball of a
random radius `R` of finite moments is dominated by a measurable `H` with
`E H ≤ C (1 + E R^{4(p+d+1)})`, uniformly in the multipliers (bounded by `B`) and the partitions:
the uniform `L^q` bound of `D^iφ^π` and the two-point bound of `Smooth/Limits/Iterate` feed
`exists_measurable_majorant_randomBall`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Derivatives of the Euler composition on a random ball.** For `1 ≤ i ≤ k` and every `p`, there
is `C` such that, for all multipliers `b` bounded by `B`, partitions `π` in `[s₀, Λ]`, random radii
`R` with `E |R|^{4(p+d+1)} ≤ K`, the supremum of `‖D^iφ^π(y)‖^p` over `|y| ≤ R` is at most a
measurable `H` with `E H ≤ C (1 + K)`. -/
theorem IsFlowDriverK.exists_measurable_majorant_iteratedFDeriv_randomBall
    [IsProbabilityMeasure P] (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ (R : Ω → ℝ) {K : ℝ}, Measurable R → 0 ≤ K →
      (∫⁻ ω, ‖R ω‖ₑ ^ (4 * (p + d + 1)) ∂P) ≤ ENNReal.ofReal K →
      ∃ H : Ω → ℝ≥0∞, Measurable H ∧
        (∀ ω, ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω),
          ‖iteratedFDeriv ℝ i (flowEuler V b π ω) y‖ₑ ^ p ≤ H ω) ∧
        ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (C * (1 + K)) := by
  set q := p + d + 1 with hq
  have hq1 : 1 ≤ q := by omega
  obtain ⟨C₁, hC₁, hmaj⟩ := exists_measurable_majorant_randomBall (d := d) (p := q) hq1 (by omega)
  obtain ⟨L, hL⟩ := h.exists_moment_iteratedFDeriv_flowEuler_le B (q := 2 * q) (by omega)
  obtain ⟨M, hM0, hM⟩ := h.exists_lintegral_iteratedFDeriv_sub_le B (q := 2 * q) (by omega)
  refine ⟨1 + C₁ * (1 + max L 0 + M), by positivity, fun b hb π hπ hmem R K hR hK0 hK => ?_⟩
  set A : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun y ω => ‖iteratedFDeriv ℝ i (flowEuler V b π ω) y‖
    with hA
  have hAm (y : EuclideanSpace ℝ (Fin d)) : Measurable (A y) :=
    ((h.stronglyMeasurable_iteratedFDeriv_flowEuler (by omega) b π).comp_measurable
      (measurable_id.prodMk measurable_const)).norm.measurable
  have hAc (ω : Ω) : Continuous fun y => A y ω :=
    ((contDiff_flowEuler h.smooth_k π ω).continuous_iteratedFDeriv
      (by exact_mod_cast (show i ≤ k + 2 by omega))).norm
  have h0 : (∫⁻ ω, ‖A 0 ω‖ₑ ^ (2 * q) ∂P) ≤ ENNReal.ofReal (max L 0) := by
    obtain ⟨hint, hle⟩ := hL b hb π hπ hmem i hi1 (by omega) 0
    refine (lintegral_mono fun ω => ?_).trans (flowJet_lintegral_enorm_pow_le hint
      (hle.trans (le_max_left L 0)))
    rw [enorm_norm]
  have hinc : ∀ y z, ∫⁻ ω, ‖A y ω - A z ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal (M * ‖y - z‖ ^ (2 * q)) := by
    intro y z
    refine (lintegral_mono fun ω => ?_).trans (hM b hb π hπ hmem i hi1 hik y z)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    exact abs_norm_sub_norm_le _ _
  obtain ⟨H, hHm, hH, hHint⟩ := hmaj P A R (le_max_right L 0) hM0 hK0 hAm hAc hR h0 hinc hK
  refine ⟨fun ω => 1 + H ω, measurable_const.add hHm, fun ω => ?_, ?_⟩
  · refine iSup_le fun ⟨y, hy⟩ => ?_
    have h1 : ‖A y ω‖ₑ ^ p ≤ 1 + ‖A y ω‖ₑ ^ q := by
      rcases le_total ‖A y ω‖ₑ 1 with h | h
      · exact (pow_le_one' h p).trans le_self_add
      · exact (pow_le_pow_right' h (by omega : p ≤ q)).trans le_add_self
    show ‖iteratedFDeriv ℝ i (flowEuler V b π ω) y‖ₑ ^ p ≤ 1 + H ω
    rw [← enorm_norm]
    exact h1.trans (add_le_add le_rfl ((le_iSup (fun z : Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin d)) (R ω) => ‖A z ω‖ₑ ^ q) ⟨y, hy⟩).trans (hH ω)))
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add le_rfl hHint).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg hC₁ hK0, mul_nonneg hC₁ hM0, mul_nonneg hC₁ (le_max_right L 0), hK0]

end MatrixChaos
