module

public import MatrixChaos.Composition.Driver.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.Moments.Steps
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # A weighted random-field term of a flow driver

For a random field `A_ω(y)` in `E →L[ℝ] E` built from the increment of a flow driver over `[u, u']`
(continuous in `y`, centred, with a second moment bound `w y`), a point `Y` and a vector `r`
both measurable at time `u`, the term `A(Y) r` is measurable at time `u'`, conditionally centred
given time `u`, and has second moment at most `E[‖r‖² w(Y)]`. Here `r` is unbounded: only the
weight `‖r‖²` enters. This is the martingale-orthogonality step for the Jacobian sums,
`sections/07-pf-composition.tex:3`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **One term of a martingale transform with an unbounded weight.** -/
theorem IsFlowDriver.fieldTerm_data (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0} (hu : s₀ ≤ u)
    (huu' : u ≤ u') (hu' : u' ≤ Λ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {A : Ω → X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA : ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance] fun ω => A ω y)
    (hAc : ∀ ω, Continuous (A ω)) (hA0 : ∀ y, Integrable (fun ω => A ω y) P ∧ ∫ ω, A ω y ∂P = 0)
    {w : X → ℝ≥0∞} (hw : ∀ y, ∫⁻ ω, ‖A ω y‖ₑ ^ 2 ∂P ≤ w y) {Y : Ω → X} (hY : Measurable[𝓕 u] Y)
    {r : Ω → EuclideanSpace ℝ (Fin d)} (hr : Measurable[𝓕 u] r)
    (hfin : ∫⁻ ω, ‖r ω‖ₑ ^ 2 * w (Y ω) ∂P ≠ ⊤) :
    Measurable[𝓕 u'] (fun ω => A ω (Y ω) (r ω)) ∧ MemLp (fun ω => A ω (Y ω) (r ω)) 2 P ∧
      ∫⁻ ω, ‖A ω (Y ω) (r ω)‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖r ω‖ₑ ^ 2 * w (Y ω) ∂P ∧
      P[fun ω => A ω (Y ω) (r ω) | 𝓕 u] =ᵐ[P] 0 := by
  have hmono : 𝓕 u ≤ 𝓕 u' := h.mono u u' hu huu'
  have hind := h.measurable_indep_field hu huu' hu' hA
  have hAm' : ∀ y, Measurable[𝓕 u'] fun ω => A ω y := fun y => (hA y).mono (iSup_le fun x =>
    (h.measurable_increment ⟨hu, huu'⟩ ⟨hu.trans huu', le_rfl⟩ hu' x).comap_le) le_rfl
  obtain ⟨hnm, hb⟩ := h.enorm_field_bound hu huu' hu' hA hAc (m := 2) hw hY
  have hAY : StronglyMeasurable[𝓕 u'] fun ω => A ω (Y ω) := by
    let _ : MeasurableSpace Ω := 𝓕 u'
    exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun y ω => A ω y) hAc (fun y => (hAm' y).stronglyMeasurable)).comp_measurable
        ((hY.mono hmono le_rfl).prodMk measurable_id)
  have hξm : StronglyMeasurable[𝓕 u'] fun ω => A ω (Y ω) (r ω) := by
    let _ : MeasurableSpace Ω := 𝓕 u'
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (hAY.prodMk (hr.mono hmono le_rfl).stronglyMeasurable)
  have hbound : ∫⁻ ω, ‖A ω (Y ω) (r ω)‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖r ω‖ₑ ^ 2 * w (Y ω) ∂P := by
    have hH : Measurable[𝓕 u] fun ω => ‖r ω‖ₑ ^ 2 := by
      let _ : MeasurableSpace Ω := 𝓕 u
      exact hr.enorm.pow_const 2
    refine le_trans (lintegral_mono fun ω => ?_) (hb (fun ω => ‖r ω‖ₑ ^ 2) hH)
    calc ‖A ω (Y ω) (r ω)‖ₑ ^ 2 ≤ (‖A ω (Y ω)‖ₑ * ‖r ω‖ₑ) ^ 2 := by
          gcongr
          exact ContinuousLinearMap.le_opENorm _ _
      _ = ‖r ω‖ₑ ^ 2 * ‖A ω (Y ω)‖ₑ ^ 2 := by rw [mul_pow, mul_comm]
  have haes : AEStronglyMeasurable (fun ω => A ω (Y ω) (r ω)) P := (hξm.mono (h.le u')).aestronglyMeasurable
  have hξ : MemLp (fun ω => A ω (Y ω) (r ω)) 2 P := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top haes]
    simpa using lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin hbound)
  refine ⟨hξm.measurable, hξ, hbound, ?_⟩
  have hint := hξ.integrable one_le_two
  have hAm : ∀ p : X × EuclideanSpace ℝ (Fin d), Measurable fun ω => A ω p.1 := fun p => hind.1 p.1
  have hindp : Indep (⨆ p : X × EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => A ω p.1) inferInstance) (𝓕 u) P :=
    indep_of_indep_of_le_left hind.2 (iSup_le fun p =>
      le_iSup (fun y => MeasurableSpace.comap (fun ω => A ω y) inferInstance) p.1)
  have hco : ∀ i : Fin d, ∀ᵐ ω ∂P, (P[fun ω => A ω (Y ω) (r ω) | 𝓕 u] ω) i = 0 := fun i => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := 𝓕 u) hint
    have h2 := condExp_comp_randomPoint (P := P) (h.le u) (A := fun ω p => A ω p.1)
      (fun ω => show Continuous fun p : X × EuclideanSpace ℝ (Fin d) => A ω p.1 from
        (hAc ω).comp continuous_fst) hAm hindp (Y := fun ω => (Y ω, r ω))
      (hY.prodMk hr) (h := fun p a => a p.2 i)
      (by fun_prop) ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint)
    filter_upwards [h1, h2] with ω e₁ e₂
    refine e₁.trans (e₂.trans ?_)
    have h3 : ∫ ω', A ω' (Y ω) (r ω) ∂P = 0 := by
      rw [← ContinuousLinearMap.integral_apply (hA0 (Y ω)).1, (hA0 (Y ω)).2]
      rfl
    rw [show (fun ω' => (A ω' (Y ω) (r ω)).ofLp i) = fun ω' =>
      EuclideanSpace.proj (𝕜 := ℝ) i (A ω' (Y ω) (r ω)) from rfl,
      ContinuousLinearMap.integral_comp_comm _ ((hA0 (Y ω)).1.apply_continuousLinearMap (r ω)), h3]
    rfl
  filter_upwards [ae_all_iff.2 hco] with ω hω
  exact PiLp.ext hω

end MatrixChaos
