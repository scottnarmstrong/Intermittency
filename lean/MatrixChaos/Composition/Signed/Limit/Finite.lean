module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import MatrixChaos.Composition.Signed.Limit.Weighted
import Mathlib.MeasureTheory.Integral.Prod

/-! # Almost sure local finiteness of the weights `∫ |y| 1{|A(y)| ≤ R} dy`

`sections/07-pf-composition.tex:21-23`: `I_R := ∫ |y| 1{|φ_∞(y)| ≤ R} dy` has finite expectation by the tail
bound `(e.pf.comp.tail)`, hence is almost surely finite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `ω ↦ ∫ |y| 1{|A(ω, y)| ≤ R} dy` is measurable. -/
theorem measurable_lintegral_norm_le {A : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable (Function.uncurry A)) (R : ℝ) :
    Measurable fun ω => ∫⁻ y in {y | ‖A ω y‖ ≤ R}, ‖y‖ₑ := by
  have hS : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R} :=
    measurableSet_le hA.norm measurable_const
  have hf : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator (fun p => ‖p.2‖ₑ) p :=
    (measurable_snd.enorm).indicator hS
  have e : (fun ω => ∫⁻ y in {y | ‖A ω y‖ ≤ R}, ‖y‖ₑ) = fun ω => ∫⁻ y,
      {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator (fun p => ‖p.2‖ₑ) (ω, y) := by
    funext ω
    rw [← lintegral_indicator (measurableSet_le (hA.of_uncurry_left.norm) measurable_const)]
    rfl
  rw [e]
  exact hf.lintegral_prod_right'

/-- **`I_R < ∞` almost surely**, from the tail bound `P(|A(y)| ≤ R) ≤ T (1+|y|)^{-(2d+4)}`. -/
theorem ae_lintegral_norm_le_lt_top [SFinite P]
    {A : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable (Function.uncurry A)) {R : ℝ} {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (hTA : ∀ y, P {ω | ‖A ω y‖ ≤ R} ≤ T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) :
    ∀ᵐ ω ∂P, ∫⁻ y in {y | ‖A ω y‖ ≤ R}, ‖y‖ₑ < ⊤ := by
  refine ae_lt_top (measurable_lintegral_norm_le hA R) ?_
  have hS : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R} :=
    measurableSet_le hA.norm measurable_const
  have e : ∀ ω, ∫⁻ y in {y | ‖A ω y‖ ≤ R}, ‖y‖ₑ = ∫⁻ y,
      {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator (fun p => ‖p.2‖ₑ) (ω, y) :=
    fun ω => by
      rw [← lintegral_indicator (measurableSet_le (hA.of_uncurry_left.norm) measurable_const)]
      rfl
  simp only [e]
  have hf : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator (fun p => ‖p.2‖ₑ) p :=
    (measurable_snd.enorm).indicator hS
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have hy : ∀ y : EuclideanSpace ℝ (Fin d), ∫⁻ ω,
      {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator (fun p => ‖p.2‖ₑ) (ω, y) ∂P ≤
        T * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 3 : ℕ) : ℝ))) := fun y => by
    have hSy : MeasurableSet {ω | ‖A ω y‖ ≤ R} :=
      measurableSet_le (hA.comp (measurable_id.prodMk measurable_const)).norm measurable_const
    have : ∀ ω, {p : Ω × EuclideanSpace ℝ (Fin d) | ‖A p.1 p.2‖ ≤ R}.indicator
        (fun p => ‖p.2‖ₑ) (ω, y) = {ω | ‖A ω y‖ ≤ R}.indicator (fun _ => ‖y‖ₑ) ω := fun ω => by
      by_cases h : ‖A ω y‖ ≤ R <;> simp [h]
    simp only [this]
    rw [lintegral_indicator hSy, setLIntegral_const]
    calc ‖y‖ₑ * P {ω | ‖A ω y‖ ≤ R} ≤ ‖y‖ₑ * (T * ENNReal.ofReal
          ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) := by gcongr; exact hTA y
      _ = T * (ENNReal.ofReal ‖y‖ * ENNReal.ofReal ((1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)))) := by
          rw [← ofReal_norm]; ring
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hu : (0 : ℝ) < 1 + ‖y‖ := by positivity
          have h4 : (1 + ‖y‖) ^ (-((2 * d + 3 : ℕ) : ℝ)) =
              (1 + ‖y‖) * (1 + ‖y‖) ^ (-((2 * d + 4 : ℕ) : ℝ)) := by
            rw [← Real.rpow_one_add' hu.le (by push_cast; linarith)]
            congr 1; push_cast; ring
          rw [h4]
          exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg y]) (by positivity)
  refine ((lintegral_mono hy).trans_lt ?_).ne
  rw [lintegral_const_mul' _ _ hT]
  exact ENNReal.mul_lt_top hT.lt_top (lintegral_ofReal_one_add_norm_lt_top (by push_cast; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]))

/-- If `G(z, y) = 0` for `|z| > R` and `|G(z, y)| ≤ Λ |y|`, then `y ↦ G(A(y), y)` is integrable as soon
as `∫ |y| 1{|A(y)| ≤ R} dy < ∞`. -/
theorem integrable_comp_of_lintegral_lt_top {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R Λ : ℝ} (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ z y, R < ‖z‖ → G z y = 0)
    (hGb : ∀ z y, |G z y| ≤ Λ * ‖y‖) {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (h : ∫⁻ y in {y | ‖A y‖ ≤ R}, ‖y‖ₑ < ⊤) :
    Integrable fun y => G (A y) y := by
  have hS : MeasurableSet {y | ‖A y‖ ≤ R} := measurableSet_le hA.norm measurable_const
  have hg : Integrable ({y | ‖A y‖ ≤ R}.indicator fun y => ‖y‖) := by
    rw [integrable_indicator_iff hS]
    exact ⟨continuous_norm.aestronglyMeasurable, by simpa [HasFiniteIntegral] using h⟩
  refine Integrable.mono' (hg.const_mul Λ) (hGm.comp (hA.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  by_cases hy : ‖A y‖ ≤ R
  · simpa [Set.indicator_of_mem (show y ∈ {y | ‖A y‖ ≤ R} from hy)] using hGb (A y) y
  · simp [Set.indicator_of_notMem (show y ∉ {y | ‖A y‖ ≤ R} from hy), hG0 _ _ (not_le.1 hy)]

end MatrixChaos
