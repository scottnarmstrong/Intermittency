module

public import MatrixChaos.Composition.BackInv.Step.Fixed2
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Common.RandomPoint.Freezing

/-! # One-step error of the Euler schemes at a random point of the future

For a point `Z` measurable for a σ-algebra `𝒢` independent of the increment field `ξ = W_{t_{j+1}} - W_{t_j}`,
freezing at `Z` (`condExp_comp_randomPoint`) turns the fixed-point bounds of `Step/Fixed2` into
conditional bounds: `E[‖e_j(Z)‖^p | 𝒢] ≤ C δ^p` and `‖E[e_j(Z) | 𝒢]‖ ≤ C δ^{3/2}` a.s.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace MatrixChaos

variable {d : ℕ} {Ω : Type u} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem norm_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ≤ ∑ i, |v i| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  simp [norm_smul]

/-- The one-step error field `y ↦ stepErr β ξ y` is continuous in `y`, measurable for the
`σ`-algebra of the increments and independent of `𝓕 u`. -/
private theorem stepErr_field [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) (β : ℝ) :
    (∀ ω, Continuous fun y => stepErr β (fun y => V u' ω y - V u ω y) y) ∧
    (∀ y, Measurable fun ω => stepErr β (fun y => V u' ω y - V u ω y) y) ∧
    Indep (⨆ y, MeasurableSpace.comap (fun ω => stepErr β (fun y => V u' ω y - V u ω y) y)
      inferInstance) (𝓕 u) P := by
  have hc : ∀ ω, Continuous fun y => V u' ω y - V u ω y := fun ω =>
    ((h.smooth u' ω).continuous).sub (h.smooth u ω).continuous
  have hm : ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance]
      fun ω => stepErr β (fun y => V u' ω y - V u ω y) y := by
    intro y
    have hS := fun x => flowDriver_stronglyMeasurable_increment_iSup (V := V) u u' x
    have hY : Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance]
        fun ω => y + β • (V u' ω y - V u ω y) := measurable_const.add ((hS y).measurable.const_smul β)
    have := flowDriver_measurable_eval (m := ⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance)
      (fun ω y => V u' ω y - V u ω y) hc (fun x => hS x) hY
    exact ((hS y).measurable.sub this).const_smul β
  obtain ⟨hm', hind⟩ := h.measurable_indep_field hu huu' hu'
    (A := fun ω y => stepErr β (fun y => V u' ω y - V u ω y) y) hm
  refine ⟨fun ω => ?_, hm', hind⟩
  unfold stepErr
  exact Continuous.const_smul ((hc ω).sub ((hc ω).comp (continuous_id.add ((hc ω).const_smul β)))) β

private theorem stepErr_random_point [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) (β : ℝ) (h𝒢 : 𝒢 ≤ 𝓕 u)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[𝒢] Z) :
    (∀ ω, Continuous fun y => stepErr β (fun y => V u' ω y - V u ω y) y) ∧
    (∀ y, Measurable fun ω => stepErr β (fun y => V u' ω y - V u ω y) y) ∧
    Indep (⨆ y, MeasurableSpace.comap (fun ω => stepErr β (fun y => V u' ω y - V u ω y) y)
      inferInstance) 𝒢 P ∧
    Measurable fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω) := by
  obtain ⟨hAc, hAm, hind⟩ := stepErr_field h hu huu' hu' β
  exact ⟨hAc, hAm, indep_of_indep_of_le_right hind h𝒢,
    flowDriver_measurable_eval (fun ω y => stepErr β (fun y => V u' ω y - V u ω y) y) hAc
      (fun y => (hAm y).stronglyMeasurable) (hZ.mono (h𝒢.trans (h.le u)) le_rfl)⟩

/-- Conditional `p`-th moment of the one-step error at a point measurable for `𝒢 ≤ 𝓕 u`, from the
bound at fixed points. -/
theorem IsFlowDriver.condExp_norm_stepErr_pow_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    {β : ℝ} {p : ℕ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, ∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) y‖ₑ ^ p ∂P ≤ ENNReal.ofReal K)
    (h𝒢 : 𝒢 ≤ 𝓕 u) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable[𝒢] Z) :
    Integrable (fun ω => ‖stepErr β (fun y => V u' ω y - V u ω y) (Z ω)‖ ^ p) P ∧
    P[fun ω => ‖stepErr β (fun y => V u' ω y - V u ω y) (Z ω)‖ ^ p | 𝒢] ≤ᵐ[P] fun _ => K := by
  obtain ⟨hAc, hAm, hind', hmeas⟩ := stepErr_random_point h hu huu' hu' β h𝒢 hZ
  have h𝒢' : 𝒢 ≤ mΩ := h𝒢.trans (h.le u)
  have hlin := randomPoint_lintegral_enorm_pow_le (P := P) h𝒢' hAc hAm hind' (m := p)
    (w := fun _ => ENNReal.ofReal K) hK hZ (H := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hlin
  have hint := integrable_integral_norm_pow_le hmeas hK0 hlin
  refine ⟨hint.1, ?_⟩
  have hfr := condExp_comp_randomPoint (P := P) h𝒢' hAc hAm hind' hZ
    (h := fun _ g => ‖g‖ ^ p) (by fun_prop) hint.1
  filter_upwards [hfr] with ω hω
  rw [hω]
  exact (integrable_integral_norm_pow_le (hAm (Z ω)) hK0 (hK (Z ω))).2

/-- Conditional mean of the one-step error at a point measurable for `𝒢 ≤ 𝓕 u`: if `‖E stepErr(y)‖ ≤ K`
and `E ‖stepErr(y)‖ ≤ K₁` at every fixed point, then `‖E[stepErr(Z) | 𝒢]‖ ≤ d K` a.s. -/
theorem IsFlowDriver.norm_condExp_stepErr_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    {β : ℝ} {K K₁ : ℝ} (hK₁0 : 0 ≤ K₁)
    (hK₁ : ∀ y, ∫⁻ ω, ‖stepErr β (fun y => V u' ω y - V u ω y) y‖ₑ ^ 1 ∂P ≤ ENNReal.ofReal K₁)
    (hK : ∀ y, ‖∫ ω, stepErr β (fun y => V u' ω y - V u ω y) y ∂P‖ ≤ K)
    (h𝒢 : 𝒢 ≤ 𝓕 u) {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[𝒢] Z) :
    Integrable (fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω)) P ∧
    ∀ᵐ ω ∂P, ‖(P[fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω) | 𝒢]) ω‖ ≤ d * K := by
  obtain ⟨hAc, hAm, hind', hmeas⟩ := stepErr_random_point h hu huu' hu' β h𝒢 hZ
  have h𝒢' : 𝒢 ≤ mΩ := h𝒢.trans (h.le u)
  have hint : Integrable (fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω)) P := by
    have := (h.condExp_norm_stepErr_pow_le hu huu' hu' (p := 1) hK₁0 hK₁ h𝒢 hZ).1
    exact (integrable_norm_iff hmeas.aestronglyMeasurable).1 (by simpa using this)
  refine ⟨hint, ?_⟩
  have hyint : ∀ y, Integrable (fun ω => stepErr β (fun y => V u' ω y - V u ω y) y) P := fun y => by
    have := (integrable_integral_norm_pow_le (hAm y) hK₁0 (hK₁ y)).1
    exact (integrable_norm_iff (hAm y).aestronglyMeasurable).1 (by simpa using this)
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P,
      |(P[fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω) | 𝒢]) ω i| ≤ K := by
    intro i
    have hint_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hint
    have hfr := condExp_comp_randomPoint (P := P) h𝒢' hAc hAm hind' hZ
      (h := fun _ g => g i) (by fun_prop) hint_i
    have hcomm := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_condExp_comm
      (m := 𝒢) hint
    filter_upwards [hfr, hcomm] with ω h1 h2
    have h3 : (P[fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω) | 𝒢]) ω i =
        ∫ ω', stepErr β (fun y => V u' ω' y - V u ω' y) (Z ω) i ∂P := by
      exact h2.trans h1
    rw [h3]
    have h4 : ∫ ω', stepErr β (fun y => V u' ω' y - V u ω' y) (Z ω) i ∂P =
        (∫ ω', stepErr β (fun y => V u' ω' y - V u ω' y) (Z ω) ∂P) i :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
        (hyint (Z ω))
    rw [h4]
    exact ((PiLp.norm_apply_le _ i).trans (hK _) |> fun h => by simpa [Real.norm_eq_abs] using h)
  have hall := ae_all_iff.2 hcoord
  filter_upwards [hall] with ω hω
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ i, |(P[fun ω => stepErr β (fun y => V u' ω y - V u ω y) (Z ω) | 𝒢]) ω i|
      ≤ ∑ _i : Fin d, K := Finset.sum_le_sum fun i _ => hω i
    _ = d * K := by simp

end MatrixChaos
