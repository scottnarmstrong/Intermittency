module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Driver.TwoPoint
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # `∫⁻` moments of the first two derivatives of an increment, and of their differences

For the increment `f = V_{u'} - V_u` of a flow driver, the operator norms of `Df` and `D(Df)` at a
point, and of their differences at two points, have `q`-th moments `≲ δ^{q/2}` (`δ = u' - u`), and
the differences `≲ δ^{q/2} ‖y - y'‖^q`. The jets (`IsFlowDriver.moment`,
`IsFlowDriver.integral_norm_jet_sub_rpow_le`) are stated for `iteratedFDeriv`; here are the forms
for `fderiv` (`E →L E`) and `fderiv (fderiv ·)` (`E →L E →L E`) used with `weightedSup`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem norm_fderiv_fderiv_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) ![v, e]
  simp only [sub_apply, iteratedFDeriv_two_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simpa [mul_assoc] using this

private theorem norm_fderiv_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f x) ![v, e]
  simp only [iteratedFDeriv_two_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  simpa [mul_assoc] using this

private theorem norm_fderiv_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x y : E) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y) (fun _ => v)
  simpa [iteratedFDeriv_one_apply, mul_comm] using this

private theorem lintegral_enorm_pow_le_of_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {m : ℕ} {X : Ω → E} {Y : Ω → ℝ} {c : ℝ} (e : ∀ ω, ‖X ω‖ ≤ Y ω)
    (hi : Integrable (fun ω => Y ω ^ m) P) (hc : ∫ ω, Y ω ^ m ∂P ≤ c) :
    ∫⁻ ω, ‖X ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal c := by
  have h0 : ∀ ω, 0 ≤ Y ω := fun ω => (norm_nonneg _).trans (e ω)
  have e' : ∀ ω, ‖X ω‖ₑ ^ m ≤ ENNReal.ofReal (Y ω ^ m) := fun ω => by
    rw [ENNReal.ofReal_pow (h0 ω), ← ofReal_norm]
    gcongr
    exact e ω
  refine (lintegral_mono e').trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => pow_nonneg (h0 ω) m)]
  exact ENNReal.ofReal_le_ofReal hc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Moments (`∫⁻`, exponent `q`) of the increment, of `Df` and `D(Df)` at one point, and of the
differences of `Df` and `D(Df)` at two points. -/
theorem IsFlowDriver.exists_lintegral_derivs_le [IsFiniteMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (q : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u u' : ℝ≥0, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ y y' : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖V u' ω y - V u ω y‖ₑ ^ q ∂P ≤ ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) ∧
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) ∧
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) y -
          fderiv ℝ (fun z => V u' ω z - V u ω z) y'‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) * ‖y - y'‖ ^ q) ∧
      ∫⁻ ω, ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) ∧
      ∫⁻ ω, ‖fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y -
          fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y'‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) * ‖y - y'‖ ^ q) := by
  obtain ⟨c₁, h₁⟩ := h.moment q
  obtain ⟨c₂, h₂⟩ := h.integral_norm_jet_sub_rpow_le q
  refine ⟨max (max c₁ c₂) 0, le_max_right _ _, fun u u' hu huu' hu' y y' => ?_⟩
  have m1 : ∀ n ≤ 3, Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ q ∂P ≤
        max (max c₁ c₂) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := fun n hn => by
    have := h₁ n hn u u' y hu huu' hu'
    refine ⟨this.1, this.2.trans ?_⟩
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  have m2 : ∀ n ≤ 2, Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y -
        iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y'‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y -
          iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y'‖ ^ q ∂P ≤
        max (max c₁ c₂) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) * ‖y - y'‖ ^ q := fun n hn => by
    have := h₂ n hn u u' y y' hu huu' hu'
    refine ⟨this.1, this.2.trans ?_⟩
    gcongr
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hI : ∀ n : ℕ, n ≤ 3 → ∀ {G : Type} [NormedAddCommGroup G] {X : Ω → G},
      (∀ ω, ‖X ω‖ ≤ ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖) →
      ∫⁻ ω, ‖X ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (max (max c₁ c₂) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) :=
    fun n hn G _ X hX => lintegral_enorm_pow_le_of_integral hX (m1 n hn).1 (m1 n hn).2
  have hJ : ∀ n : ℕ, n ≤ 2 → ∀ {G : Type} [NormedAddCommGroup G] {X : Ω → G},
      (∀ ω, ‖X ω‖ ≤ ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y -
        iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y'‖) →
      ∫⁻ ω, ‖X ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (max (max c₁ c₂) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) *
        ‖y - y'‖ ^ q) :=
    fun n hn G _ X hX => lintegral_enorm_pow_le_of_integral hX (m2 n hn).1 (m2 n hn).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hI 0 (by norm_num) (X := fun ω => V u' ω y - V u ω y) fun ω =>
      (norm_iteratedFDeriv_zero (𝕜 := ℝ)).ge
  · exact hI 1 (by norm_num) (X := fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) fun ω =>
      (norm_iteratedFDeriv_one (𝕜 := ℝ) _).ge
  · exact hJ 1 (by norm_num) (X := fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y -
      fderiv ℝ (fun z => V u' ω z - V u ω z) y') fun ω => norm_fderiv_sub_le _ y y'
  · exact hI 2 (by norm_num) (X := fun ω => fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y)
      fun ω => norm_fderiv_fderiv_le _ y
  · exact hJ 2 le_rfl (X := fun ω => fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y -
      fderiv ℝ (fderiv ℝ fun z => V u' ω z - V u ω z) y') fun ω => norm_fderiv_fderiv_sub_le _ y y'

end MatrixChaos
