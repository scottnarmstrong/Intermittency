module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.Weighted.Tree.Child
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# The conditional estimates in the proof of Lemma 8.4

`sections/08-exponents.tex:170`. Two statements about conditional Lebesgue expectations on a
probability space, free of shells: the conditional Cauchy–Schwarz step from `E[S^♭ | 𝒰_w]` to
`E[S^♭ | 𝒢]` for `𝒢 ⊆ 𝒰_V ⊆ 𝒰_w`, and the bound of `E[Φ(x'+x'')² | 𝒢]` on `{x'' ≤ 1}` when `x'` is
independent of `𝒢` and `x''` is `𝒢`-measurable.
-/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling.Weighted AnomalousScaling.SubGaussian
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} {𝒢 𝒰V 𝒰w m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}

/-- From a conditional bound `E[F | 𝒰_w] ≤ K Ξ Φ`, `E[Ξ² | 𝒰_V] ≤ 8` and `E[Φ² | 𝒢] ≤ B` on a
`𝒢`-measurable event `G`, with `𝒢 ⊆ 𝒰_V ⊆ 𝒰_w`, we get `E[F | 𝒢] ≤ K √8 √B` on `G`. -/
theorem exmax_condLExp_cauchy [IsProbabilityMeasure μ] (h1 : 𝒢 ≤ 𝒰V) (h2 : 𝒰V ≤ 𝒰w)
    (h3 : 𝒰w ≤ m₀) {F Ξ Φ : Ω → ℝ≥0∞} {K B : ℝ≥0∞} (hΞ : Measurable[𝒰w] Ξ)
    (hΦ : Measurable[𝒰w] Φ) (hcond : ∀ᵐ ω ∂μ, μ⁻[F | 𝒰w] ω ≤ K * Ξ ω * Φ ω)
    (hsize : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Ξ η ^ (2 : ℝ) | 𝒰V] ω ≤ 8) {G : Set Ω}
    (hΦ2 : ∀ᵐ ω ∂μ, ω ∈ G → μ⁻[fun η ↦ Φ η ^ (2 : ℝ) | 𝒢] ω ≤ B) :
    ∀ᵐ ω ∂μ, ω ∈ G → μ⁻[F | 𝒢] ω ≤ K * (8 ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
  have hv := h2.trans h3
  have hg := h1.trans hv
  have hΞm : AEMeasurable Ξ μ := (hΞ.mono h3 le_rfl).aemeasurable
  have hΦm : AEMeasurable Φ μ := (hΦ.mono h3 le_rfl).aemeasurable
  have hKm : Measurable[𝒢] fun _ : Ω ↦ K := measurable_const
  have hsize' : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Ξ η ^ (2 : ℝ) | 𝒢] ω ≤ 8 := by
    have hc := condLExp_const (mΩ := 𝒢) hg μ (8 : ℝ≥0∞)
    filter_upwards [tree_condLExp_tower h1 hv (fun η ↦ Ξ η ^ (2 : ℝ)),
      condLExp_mono (mΩ := 𝒢) (P := μ) (X := μ⁻[fun η ↦ Ξ η ^ (2 : ℝ) | 𝒰V])
        (Y := fun _ ↦ (8 : ℝ≥0∞)) hsize] with ω e hle
    rw [← e]
    exact hle.trans_eq (congrFun hc ω)
  filter_upwards [tree_condLExp_tower (μ := μ) (h1.trans h2) h3 F,
    condLExp_mono (mΩ := 𝒢) (P := μ) (X := μ⁻[F | 𝒰w]) (Y := fun ω ↦ K * (Ξ ω * Φ ω))
      (hcond.mono fun ω hω ↦ hω.trans_eq (mul_assoc K (Ξ ω) (Φ ω))),
    wtCondLExp_mul_of_measurable hg hKm (hΞm.mul hΦm),
    wtCondLExp_holder hg hΞm hΦm Real.HolderConjugate.two_two, hsize', hΦ2] with ω e hle hpull hh hs hB hG
  rw [← e]
  refine hle.trans (hpull.le.trans (mul_le_mul' le_rfl (hh.trans ?_)))
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hs) (by norm_num))
    (ENNReal.rpow_le_rpow (hB hG) (by norm_num))

/-- If `x'` is independent of `𝒢`, `x''` is `𝒢`-measurable, `E exp(s x'²) ≤ 2` and
`Φ ≤ A exp(s/128 (x'+x'')²)` on `{x'' ≤ 1}`, then `E[Φ² | 𝒢] ≤ 6A²` on `{x'' ≤ 1}`
(for `0 ≤ s ≤ 1`). -/
theorem exmax_condLExp_phi_sq [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m₀) {x' x'' : Ω → ℝ} {s A : ℝ}
    (hx' : Measurable[m₀] x') (hx'' : Measurable[𝒢] x'')
    (hx''0 : ∀ ω, 0 ≤ x'' ω) (hind : Indep 𝒢 (MeasurableSpace.comap x' inferInstance) μ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hA : 0 ≤ A) {Φ : Ω → ℝ≥0∞} (hΦm : AEMeasurable Φ μ)
    (hΦ : ∀ ω, x'' ω ≤ 1 → Φ ω ≤ ENNReal.ofReal (A * Real.exp (s / 128 * (x' ω + x'' ω) ^ 2)))
    (hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * x' ω ^ 2)) ∂μ ≤ 2) :
    ∀ᵐ ω ∂μ, x'' ω ≤ 1 → μ⁻[fun η ↦ Φ η ^ (2 : ℝ) | 𝒢] ω ≤ ENNReal.ofReal (6 * A ^ 2) := by
  classical
  let G : Set Ω := {ω | x'' ω ≤ 1}
  have hG : MeasurableSet[𝒢] G := hx'' measurableSet_Iic
  let K : ℝ := A ^ 2 * Real.exp (s / 32)
  let f : Ω × ℝ → ℝ≥0∞ := fun q ↦ G.indicator (fun _ ↦ ENNReal.ofReal K) q.1 *
    ENNReal.ofReal (Real.exp (s / 32 * q.2 ^ 2))
  have hf : Measurable[𝒢.prod inferInstance] f := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_const.indicator hG).comp (@measurable_fst Ω ℝ 𝒢 _)
    · exact (Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((measurable_const.mul ((@measurable_snd Ω ℝ 𝒢 _).pow_const 2)))))
  have hcomp := condLExp_comp_of_indep (μ := μ) (m := 𝒢) (mΩ := m₀) h𝒢 hx' hind hf
  have hpoint : ∀ ω, G.indicator (fun η ↦ Φ η ^ (2 : ℝ)) ω ≤ f (ω, x' ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      have hx1 : x'' ω ≤ 1 := hω
      have hb := hΦ ω hx1
      have h2 : Φ ω ^ (2 : ℝ) ≤ ENNReal.ofReal (K * Real.exp (s / 32 * x' ω ^ 2)) := by
        calc Φ ω ^ (2 : ℝ) ≤ ENNReal.ofReal (A * Real.exp (s / 128 * (x' ω + x'' ω) ^ 2)) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hb (by norm_num)
          _ = ENNReal.ofReal ((A * Real.exp (s / 128 * (x' ω + x'' ω) ^ 2)) ^ (2 : ℕ)) := by
              rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity)]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [mul_pow, ← Real.exp_nat_mul]
              have h1 : (x' ω + x'' ω) ^ 2 ≤ 2 * x' ω ^ 2 + 2 := by
                nlinarith only [hx1, hx''0 ω, sq_nonneg (x' ω - x'' ω)]
              have : (↑(2 : ℕ) : ℝ) * (s / 128 * (x' ω + x'' ω) ^ 2) ≤ s / 32 + s / 32 * x' ω ^ 2 := by
                push_cast
                nlinarith only [h1, hs]
              calc A ^ 2 * Real.exp ((↑(2 : ℕ) : ℝ) * (s / 128 * (x' ω + x'' ω) ^ 2))
                  ≤ A ^ 2 * Real.exp (s / 32 + s / 32 * x' ω ^ 2) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (sq_nonneg _)
                _ = K * Real.exp (s / 32 * x' ω ^ 2) := by
                    rw [Real.exp_add]; ring
      simpa [f, G, hω, ← ENNReal.ofReal_mul (show 0 ≤ K by positivity)] using h2
    · simp [hω]
  have hexp : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (s / 32 * x' ω ^ 2)) :=
    ((hx'.pow_const 2).const_mul _).exp.ennreal_ofReal
  have hint (ω₀ : Ω) : ∫⁻ ω, f (ω₀, x' ω) ∂μ ≤ G.indicator (fun _ ↦ ENNReal.ofReal K * 2) ω₀ := by
    by_cases h0 : ω₀ ∈ G
    · simp only [f, Set.indicator_of_mem h0]
      rw [lintegral_const_mul _ hexp]
      refine mul_le_mul' le_rfl ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_)).trans hgauss)
      exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _)
    · simp [f, h0]
  have hpull := wtCondLExp_mul_of_measurable (μ := μ) (m := 𝒢) h𝒢 (h := G.indicator 1)
    (X := fun η ↦ Φ η ^ (2 : ℝ)) (measurable_const.indicator hG) (hΦm.pow_const _)
  have hK : ENNReal.ofReal K * 2 ≤ ENNReal.ofReal (6 * A ^ 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (s / 32) ≤ 3 :=
      (Real.exp_le_exp.2 (by linarith only [hs1] : s / 32 ≤ 1)).trans
        ((Real.exp_one_lt_d9).le.trans (by norm_num))
    nlinarith only [he, sq_nonneg A]
  filter_upwards [hpull, hcomp, condLExp_mono (mΩ := 𝒢) (P := μ) (X := G.indicator fun η ↦ Φ η ^ (2 : ℝ))
    (Y := fun ω ↦ f (ω, x' ω)) (Filter.Eventually.of_forall hpoint)] with ω hp hc hm hω
  have h1 : G.indicator (fun η ↦ Φ η ^ (2 : ℝ)) = fun η ↦ G.indicator 1 η * Φ η ^ (2 : ℝ) := by
    funext η
    by_cases hη : η ∈ G <;> simp [hη]
  rw [h1] at hm
  have hω' : ω ∈ G := hω
  have := hm.trans' hp.ge
  simp only [Set.indicator_of_mem hω', Pi.one_apply, one_mul] at this
  calc _ ≤ _ := this
    _ = _ := hc
    _ ≤ G.indicator (fun _ ↦ ENNReal.ofReal K * 2) ω := hint ω
    _ = ENNReal.ofReal K * 2 := Set.indicator_of_mem hω' _
    _ ≤ _ := hK

end IntermittentField
