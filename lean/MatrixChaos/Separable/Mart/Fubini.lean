module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Common.Law.NullSets

/-! # Integrals of martingales over a parameter

If `(x, ω) ↦ Y x t ω` is jointly measurable and integrable, and `(Y x t)_t` is a martingale
for each `x`, then `t ↦ ∫ Y x t dμ(x)` is a martingale for a filtration which contains the null
sets. Adaptedness uses only the separate measurability in `ω` of each `Y x t`. -/

public section

open MeasureTheory Filter

namespace MatrixChaos.Separable

variable {α Ω : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- A `μ`-integral of `𝒢`-measurable random variables is a.e. equal to its conditional
expectation given `𝒢`; no joint measurability with respect to `𝒢` is assumed. -/
private theorem sepMart_integral_ae_eq_condExp {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {Y : α → Ω → ℝ}
    (hYi : Integrable (Function.uncurry Y) (μ.prod P))
    (hY : ∀ᵐ x ∂μ, StronglyMeasurable[𝒢] (Y x)) :
    (fun ω => ∫ x, Y x ω ∂μ) =ᵐ[P] P[fun ω => ∫ x, Y x ω ∂μ | 𝒢] := by
  set F : Ω → ℝ := fun ω => ∫ x, Y x ω ∂μ with hFdef
  have hF : Integrable F P := hYi.integral_prod_right
  refine hF.ae_eq_of_forall_setIntegral_eq F _ integrable_condExp fun A hA _ => ?_
  set u : Ω → ℝ := A.indicator fun _ => 1 with hu
  have hum : AEStronglyMeasurable u P := aestronglyMeasurable_const.indicator hA
  have hub : ∀ᵐ ω ∂P, ‖u ω‖ ≤ 1 := .of_forall fun ω =>
    (norm_indicator_le_norm_self _ ω).trans_eq norm_one
  have hui : Integrable u P := (integrable_const 1).indicator hA
  have hhm : StronglyMeasurable[𝒢] (P[u | 𝒢]) := stronglyMeasurable_condExp
  have hhb : ∀ᵐ ω ∂P, ‖P[u | 𝒢] ω‖ ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢) (R := (1 : ℝ)) hub
  have hhm' : AEStronglyMeasurable (P[u | 𝒢]) P := (hhm.mono h𝒢).aestronglyMeasurable
  have hset (g : Ω → ℝ) : ∫ ω in A, g ω ∂P = ∫ ω, (u * g) ω ∂P := by
    rw [← integral_indicator hA]
    congr 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [hu, hω]
  -- the conditional expectation of `1_A` can be moved onto either factor
  have hdual (g : Ω → ℝ) (hg : Integrable g P) (hgm : StronglyMeasurable[𝒢] g) :
      ∫ ω, (P[u | 𝒢] * g) ω ∂P = ∫ ω, (u * g) ω ∂P := by
    have hug : Integrable (u * g) P := hg.bdd_mul hum hub
    rw [← integral_condExp h𝒢 (f := u * g)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hgm hug hui).symm
  have h1 : ∫ ω in A, P[F | 𝒢] ω ∂P = ∫ ω, (P[u | 𝒢] * F) ω ∂P := by
    rw [hset, ← hdual _ integrable_condExp stronglyMeasurable_condExp,
      ← integral_condExp h𝒢 (f := P[u | 𝒢] * F)]
    exact integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left hhm (hF.bdd_mul hhm' hhb) hF).symm
  have hhY : Integrable (Function.uncurry fun x ω => P[u | 𝒢] ω * Y x ω) (μ.prod P) :=
    hYi.bdd_mul hhm'.comp_snd (Measure.quasiMeasurePreserving_snd.ae hhb)
  have huY : Integrable (Function.uncurry fun x ω => u ω * Y x ω) (μ.prod P) :=
    hYi.bdd_mul hum.comp_snd (Measure.quasiMeasurePreserving_snd.ae hub)
  rw [h1, hset]
  simp only [Pi.mul_apply, hFdef, ← integral_const_mul]
  rw [← integral_integral_swap hhY, ← integral_integral_swap huY]
  refine integral_congr_ae ?_
  filter_upwards [hY, hYi.prod_right_ae] with x hx hxi
  exact (hdual (Y x) hxi hx).symm

/-- A parameter integral of martingales is a martingale, if the filtration contains the null
sets. -/
theorem sepMart_martingale_integral {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type*} [Preorder ι] (ℱ : Filtration ι mΩ)
    (hℱ : ∀ t, MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} ≤ ℱ t)
    {Y : α → ι → Ω → ℝ} (hYm : ∀ t, Measurable fun p : α × Ω => Y p.1 t p.2)
    (hYi : ∀ t, Integrable (fun p : α × Ω => Y p.1 t p.2) (μ.prod P))
    (hY : ∀ᵐ x ∂μ, Martingale (Y x) ℱ P) :
    Martingale (fun t ω => ∫ x, Y x t ω ∂μ) ℱ P := by
  have hi (t : ι) : Integrable (fun ω => ∫ x, Y x t ω ∂μ) P := (hYi t).integral_prod_right
  have hadp (t : ι) : StronglyMeasurable[ℱ t] fun ω => ∫ x, Y x t ω ∂μ := by
    have hm : Measurable fun ω => ∫ x, Y x t ω ∂μ :=
      (hYm t).stronglyMeasurable.integral_prod_left'.measurable
    have h := measurable_sup_nullSets_of_ae_eq (P := P) (ℱ.le t) hm
      (stronglyMeasurable_condExp (m := ℱ t)).measurable
      (sepMart_integral_ae_eq_condExp (ℱ.le t) (Y := fun x => Y x t) (hYi t)
        (hY.mono fun x hx => hx.stronglyMeasurable t))
    rw [sup_eq_left.2 (hℱ t)] at h
    exact h.stronglyMeasurable
  refine ⟨hadp, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun S hS _ => ?_) (hadp s).aestronglyMeasurable).symm
  have hr (u : ι) : Integrable (Function.uncurry fun ω x => Y x u ω) ((P.restrict S).prod μ) := by
    have h : IntegrableOn (fun p : α × Ω => Y p.1 u p.2) (Set.univ ×ˢ S) (μ.prod P) :=
      (hYi u).integrableOn
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h.swap
  rw [integral_integral_swap (hr s), integral_integral_swap (hr t)]
  exact integral_congr_ae (hY.mono fun x hx => hx.setIntegral_eq hst hS)

end MatrixChaos.Separable
