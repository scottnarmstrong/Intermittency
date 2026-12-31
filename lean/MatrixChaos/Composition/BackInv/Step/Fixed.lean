module

public import MatrixChaos.Composition.BackInv.Step.Drift
public import MatrixChaos.Composition.BackInv.Step.Jets
public import MatrixChaos.Composition.BackInv.Step.Moment
public import MatrixChaos.Composition.BackInv.Step.Sup
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Jets
import MatrixChaos.Composition.Moments.Steps
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The one-step error of a flow driver at a fixed point

For a flow driver `V` and the increment `f = V_{u'} - V_u`, `δ = u' - u`, `|β| ≤ B`, the error
`stepErr β f z = β (f z - f (z + β f z))` of a backward Euler step followed by a forward one has
`E ‖stepErr‖^p ≲ δ^p` and `‖E stepErr‖ ≲ δ^{3/2}`, uniformly in `z`: the weighted suprema of `Df` and
`D²f` (`weightedSup`) have `q`-th moments `≲ δ^{q/2}`, and the first-order term
`β² E[Df(z) f(z)]` vanishes by `IsFlowDriver.drift_zero`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

universe u

namespace MatrixChaos

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem rpow_half_nat {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    δ ^ ((m : ℝ) / 2) = (Real.sqrt δ) ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ]
  congr 1
  ring

private theorem lintegral_pow_le_of_pow_le [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {p n : ℕ}
    (hpn : p ≤ n) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∫⁻ ω, X ω ^ n ∂P ≤ ENNReal.ofReal (C * δ ^ n)) :
    ∫⁻ ω, X ω ^ p ∂P ≤ ENNReal.ofReal ((1 + C) * δ ^ p) := by
  have ht0 : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  calc ∫⁻ ω, X ω ^ p ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal δ ^ p + (ENNReal.ofReal δ ^ (n - p))⁻¹ * X ω ^ n) ∂P :=
        lintegral_mono fun ω => enn_pow_le_add_inv_mul hpn ht0 ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal δ ^ p + (ENNReal.ofReal δ ^ (n - p))⁻¹ * ∫⁻ ω, X ω ^ n ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (pow_ne_zero _ ht0))]
    _ ≤ ENNReal.ofReal δ ^ p + (ENNReal.ofReal δ ^ (n - p))⁻¹ * ENNReal.ofReal (C * δ ^ n) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_inv_of_pos
          (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        have : δ ^ n = δ ^ (n - p) * δ ^ p := by rw [← pow_add, Nat.sub_add_cancel hpn]
        rw [this]
        field_simp

private theorem increment_fields [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V) (u u' : ℝ≥0) :
    (∀ ω, ContDiff ℝ 2 fun y => V u' ω y - V u ω y) ∧
    (∀ y, Measurable fun ω => V u' ω y - V u ω y) ∧
    (∀ y, Measurable fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) ∧
    (∀ y, Measurable fun ω => fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y) := by
  have hf2 : ∀ ω, ContDiff ℝ 2 fun y => V u' ω y - V u ω y := fun ω =>
    ((h.smooth u' ω).sub (h.smooth u ω)).of_le (by norm_num)
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hDm : ∀ y, StronglyMeasurable fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y :=
    fun y => (h.stronglyMeasurable_jets u u' hfm y 0).1
  refine ⟨hf2, fun y => (hfm y).measurable, fun y => (hDm y).measurable, fun y => ?_⟩
  exact (measurable_fderiv_comp (f := fun ω z => fderiv ℝ (fun w => V u' ω w - V u ω w) z)
    (fun ω => (hf2 ω).fderiv_right (m := 1) (by norm_num)) hDm measurable_const).measurable

/-- `E ‖stepErr‖^p ≲ δ^p` uniformly in the point, for the increment of a flow driver. -/
theorem IsFlowDriver.exists_lintegral_stepErr_pow_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u u' : ℝ≥0, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ β : ℝ, |β| ≤ B →
      ∀ z : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) z‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (C * ((u' - u : ℝ≥0) : ℝ) ^ p) := by
  set n := p + d + 2 with hn
  obtain ⟨c2, hc2, h2⟩ := h.exists_lintegral_derivs_le (2 * n)
  obtain ⟨c6, hc6, h6⟩ := h.exists_lintegral_derivs_le (6 * n)
  obtain ⟨CS, hCS, hS⟩ := lintegral_weightedSup_pow_le.{0, u} (d := d) (q := 2 * n) (by omega)
    (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  refine ⟨1 + (16 ^ n * |B| ^ (2 * n) * (|B| ^ (2 * n) + |B| ^ (6 * n)) * (c2 + c6 * (Λ : ℝ) ^ (2 * n)) +
    CS * (c2 + c2)), by positivity, fun u u' hu huu' hu' β hβ z => ?_⟩
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  have hδΛ : δ ≤ Λ := by
    rw [hδ]; exact_mod_cast tsub_le_self.trans hu'
  have hBabs : B = |B| := by rw [abs_of_nonneg ((abs_nonneg _).trans hβ)]
  obtain ⟨hf2, hm0, hm1, hm2⟩ := increment_fields h u u'
  rcases hδ0.eq_or_lt with hz | hpos
  · -- `δ = 0`: the increment vanishes
    have hu : u' = u := by
      have : (u' - u : ℝ≥0) = 0 := by rw [hδ] at hz; exact_mod_cast hz.symm
      exact le_antisymm (tsub_eq_zero_iff_le.1 this) huu'
    subst hu
    simp [stepErr, ← hz, show p ≠ 0 by omega]
  have key : ∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) z‖ₑ ^ n ∂P ≤
      ENNReal.ofReal ((16 ^ n * |B| ^ (2 * n) * (|B| ^ (2 * n) + |B| ^ (6 * n)) *
        (c2 + c6 * (Λ : ℝ) ^ (2 * n)) + CS * (c2 + c2)) * δ ^ n) := by
    have e2 : δ ^ (((2 * n : ℕ) : ℝ) / 2) = δ ^ n := by
      rw [show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    have e6 : δ ^ (((6 * n : ℕ) : ℝ) / 2) = δ ^ (3 * n) := by
      rw [show (((6 * n : ℕ) : ℝ) / 2) = ((3 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hMn : 0 ≤ c2 * δ ^ (((2 * n : ℕ) : ℝ) / 2) := by positivity
    have hΘ := hS P (fun y ω => fderiv ℝ (fun w => V u' ω w - V u ω w) y) z hMn hMn hm1
      (fun ω => (hf2 ω).continuous_fderiv (by norm_num))
      (h2 u u' hu huu' hu' z z).2.1 fun y y' => (h2 u u' hu huu' hu' y y').2.2.1
    have step1 := lintegral_stepErr_pow_le (P := P) (f := fun ω y => V u' ω y - V u ω y)
      (fun ω => (hf2 ω).differentiable (by norm_num)) (z := z) hβ
      (Θ := weightedSup (fun y ω => fderiv ℝ (fun w => V u' ω w - V u ω w) y) z)
      (fun ω y => enorm_le_weightedSup_mul (fun y ω => fderiv ℝ (fun w => V u' ω w - V u ω w) y) z y ω)
      (hm0 z).enorm n
    have a0 := (h2 u u' hu huu' hu' z z).1
    have b0 := (h6 u u' hu huu' hu' z z).1
    rw [e2] at a0 hΘ
    rw [e6] at b0
    have hΛ : δ ^ (3 * n) ≤ (Λ : ℝ) ^ (2 * n) * δ ^ n := by
      rw [show 3 * n = 2 * n + n by ring, pow_add]
      gcongr
    refine step1.trans ?_
    calc _ ≤ ENNReal.ofReal (16 ^ n * |B| ^ (2 * n) * (|B| ^ (2 * n) + |B| ^ (6 * n))) *
          (ENNReal.ofReal (c2 * δ ^ n) + ENNReal.ofReal (c6 * δ ^ (3 * n))) +
          ENNReal.ofReal (CS * (c2 * δ ^ n + c2 * δ ^ n)) := by
          rw [← hBabs] at *
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hK : 0 ≤ 16 ^ n * |B| ^ (2 * n) * (|B| ^ (2 * n) + |B| ^ (6 * n)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛ hc6) hK]
  exact lintegral_pow_le_of_pow_le (X := fun ω => ‖stepErr β (fun y => V u' ω y - V u ω y) z‖ₑ)
    (by omega) hpos (by positivity) key

/-- The one-step error at a fixed point is a random variable. -/
theorem IsFlowDriver.measurable_stepErr [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (u u' : ℝ≥0) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => stepErr β (fun y => V u' ω y - V u ω y) z := by
  obtain ⟨hf2, hm0, -, -⟩ := increment_fields h u u'
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have := flowDriver_measurable_eval (fun ω y => V u' ω y - V u ω y)
    (fun ω => (hf2 ω).continuous) hfm
    (Y := fun ω => z + β • (V u' ω z - V u ω z)) (measurable_const.add ((hm0 z).const_smul β))
  exact ((hm0 z).sub this).const_smul β

/-- The one-step error is integrable, and `‖E stepErr‖ ≲ δ^{3/2}` uniformly in the point:
`E stepErr = -β E R` with `R` the second-order Taylor remainder, as `E[Df(z) f(z)] = 0`. -/
theorem IsFlowDriver.exists_norm_integral_stepErr_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u u' : ℝ≥0, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ β : ℝ, |β| ≤ B →
      ∀ z : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => stepErr β (fun y => V u' ω y - V u ω y) z) P ∧
      ‖∫ ω, stepErr β (fun y => V u' ω y - V u ω y) z ∂P‖ ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨c4, hc4, h4⟩ := h.exists_lintegral_derivs_le 4
  obtain ⟨c8, hc8, h8⟩ := h.exists_lintegral_derivs_le 8
  obtain ⟨cq, hcq, hq⟩ := h.exists_lintegral_derivs_le (d + 2)
  obtain ⟨CS, hCS, hS⟩ := lintegral_weightedSup_pow_le.{0, u} (d := d) (q := d + 2) le_rfl
    (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  refine ⟨8 * |B| ^ 2 * (|B| ^ 4 + |B| ^ 8) * (c4 + c8 * (Λ : ℝ) ^ 2) + (1 + CS * (cq + cq)),
    by positivity, fun u u' hu huu' hu' β hβ z => ?_⟩
  set δ : ℝ := ((u' - u : ℝ≥0) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  have hδΛ : δ ≤ Λ := by
    rw [hδ]; exact_mod_cast tsub_le_self.trans hu'
  have hBabs : B = |B| := by rw [abs_of_nonneg ((abs_nonneg _).trans hβ)]
  obtain ⟨hf2, hm0, hm1, hm2⟩ := increment_fields h u u'
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hem := h.measurable_stepErr u u' β z
  obtain ⟨C₁', _, hA'⟩ := h.exists_lintegral_stepErr_pow_le B (p := 1) le_rfl
  have hint : Integrable (fun ω => stepErr β (fun y => V u' ω y - V u ω y) z) P := by
    refine ⟨hem.aestronglyMeasurable, ?_⟩
    have := hA' u u' hu huu' hu' β hβ z
    simp only [pow_one] at this
    exact lt_of_le_of_lt this ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rcases hδ0.eq_or_lt with hz | hpos
  · have hu : u' = u := by
      have : (u' - u : ℝ≥0) = 0 := by rw [hδ] at hz; exact_mod_cast hz.symm
      exact le_antisymm (tsub_eq_zero_iff_le.1 this) huu'
    subst hu
    simp [stepErr, ← hz]
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hpos
  set s := Real.sqrt δ with hsdef
  have hs2 : s ^ 2 = δ := Real.sq_sqrt hδ0
  have hMq : 0 ≤ cq * δ ^ (((d + 2 : ℕ) : ℝ) / 2) := by positivity
  have hΘ := hS P (fun y ω => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) y) z hMq hMq hm2
    (fun ω => (((hf2 ω).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)))
    (hq u u' hu huu' hu' z z).2.2.2.1 fun y y' => (hq u u' hu huu' hu' y y').2.2.2.2
  rw [rpow_half_nat hδ0] at hΘ
  have hΘ2 : ∫⁻ ω, weightedSup (fun y ω => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) y) z ω ^ 2 ∂P ≤
      ENNReal.ofReal ((1 + CS * (cq + cq)) * s ^ 2) :=
    lintegral_pow_le_of_pow_le (by omega) hs (by positivity)
      (hΘ.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
  have a4 := (h4 u u' hu huu' hu' z z).1
  have a8 := (h8 u u' hu huu' hu' z z).1
  rw [rpow_half_nat hδ0] at a4 a8
  have step := lintegral_stepErr_add_le (P := P) (f := fun ω y => V u' ω y - V u ω y) hf2 (z := z) hβ
    (Θ := weightedSup (fun y ω => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) y) z)
    (fun ω y => enorm_le_weightedSup_mul
      (fun y ω => fderiv ℝ (fderiv ℝ fun w => V u' ω w - V u ω w) y) z y ω)
    (hm0 z).enorm (c := s⁻¹) (inv_pos.2 hs)
  have hw := h.integrable_fderiv_apply_self hu huu' hu' z
  have hw0 := h.integral_fderiv_apply_self hu huu' hu' z
  have hF : ∫ ω, stepErr β (fun y => V u' ω y - V u ω y) z ∂P =
      ∫ ω, (stepErr β (fun y => V u' ω y - V u ω y) z +
        β ^ 2 • fderiv ℝ (fun y => V u' ω y - V u ω y) z (V u' ω z - V u ω z)) ∂P := by
    have hw' : Integrable (fun ω => β ^ 2 • fderiv ℝ (fun y => V u' ω y - V u ω y) z
        (V u' ω z - V u ω z)) P := hw.smul (β ^ 2)
    rw [integral_add hint hw', integral_smul (β ^ 2) (fun ω => fderiv ℝ (fun y => V u' ω y - V u ω y) z
        (V u' ω z - V u ω z)), hw0, smul_zero, add_zero]
  have hbound : ∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) z +
        β ^ 2 • fderiv ℝ (fun y => V u' ω y - V u ω y) z (V u' ω z - V u ω z)‖ₑ ∂P ≤
      ENNReal.ofReal (((8 * |B| ^ 2 * (|B| ^ 4 + |B| ^ 8)) * (c4 + c8 * (Λ : ℝ) ^ 2) +
        (1 + CS * (cq + cq))) * s ^ 3) := by
    rw [hBabs] at step
    have hinv : (ENNReal.ofReal s⁻¹)⁻¹ = ENNReal.ofReal s := by
      rw [ENNReal.ofReal_inv_of_pos hs, inv_inv]
    rw [hinv] at step
    refine step.trans ?_
    set K₂ := 8 * |B| ^ 2 * (|B| ^ 4 + |B| ^ 8) with hK₂
    have hK₂0 : 0 ≤ K₂ := by positivity
    have hs4 : s ^ 4 ≤ (Λ : ℝ) ^ 2 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; gcongr
    calc _ ≤ ENNReal.ofReal (s⁻¹ * K₂) *
          (ENNReal.ofReal (c4 * s ^ 4) + ENNReal.ofReal (c8 * s ^ 8)) +
          ENNReal.ofReal s * ENNReal.ofReal ((1 + CS * (cq + cq)) * s ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (s⁻¹ * K₂ * (c4 * s ^ 4 + c8 * s ^ 8) +
          s * ((1 + CS * (cq + cq)) * s ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : s⁻¹ * K₂ * (c4 * s ^ 4 + c8 * s ^ 8) =
              K₂ * (c4 * s ^ 3 + c8 * (s ^ 3 * s ^ 4)) := by field_simp
          rw [e1]
          have : c8 * (s ^ 3 * s ^ 4) ≤ c8 * (s ^ 3 * (Λ : ℝ) ^ 2) := by gcongr
          nlinarith [mul_le_mul_of_nonneg_left this hK₂0, pow_pos hs 3]
  calc ‖∫ ω, stepErr β (fun y => V u' ω y - V u ω y) z ∂P‖
      ≤ (∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) z +
        β ^ 2 • fderiv ℝ (fun y => V u' ω y - V u ω y) z (V u' ω z - V u ω z)‖ₑ ∂P).toReal := by
        rw [hF]
        refine (norm_integral_le_lintegral_norm (fun ω => stepErr β (fun y => V u' ω y - V u ω y) z +
          β ^ 2 • fderiv ℝ (fun y => V u' ω y - V u ω y) z (V u' ω z - V u ω z))).trans_eq ?_
        simp only [ofReal_norm]
    _ ≤ (ENNReal.ofReal (((8 * |B| ^ 2 * (|B| ^ 4 + |B| ^ 8)) * (c4 + c8 * (Λ : ℝ) ^ 2) +
        (1 + CS * (cq + cq))) * s ^ 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = _ := by
        have e3 : δ ^ ((3 : ℝ) / 2) = s ^ 3 := by simpa using rpow_half_nat hδ0 3
        rw [ENNReal.toReal_ofReal (by positivity), e3]

end MatrixChaos
