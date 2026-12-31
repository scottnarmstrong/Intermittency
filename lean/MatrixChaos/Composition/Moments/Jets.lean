module

public import MatrixChaos.Composition.Driver.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Driver.TwoPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # The jets of the increments of a flow driver

For an increment `f = V_{u'} - V_u` of a flow driver: moments of `f`, `Df`, `D²f` and of their
differences at two points, in `∫⁻` form; measurability for the `σ`-algebra of the increments; and
the vanishing of the means of `Df` and `D²f`, which follows from `E f(x) = 0`
(`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The increment of a flow driver is `C³`. -/
theorem IsFlowDriver.contDiff_increment (h : IsFlowDriver P 𝓕 s₀ Λ V) (u u' : ℝ≥0) (ω : Ω) :
    ContDiff ℝ 3 fun z => V u' ω z - V u ω z :=
  (h.smooth u' ω).sub (h.smooth u ω)

/-- The derivative of `z ↦ Df(z) e` is the second derivative of `f` with one slot filled. -/
theorem flowDriver_fderiv_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) (x v e : E) :
    fderiv ℝ (fun z => fderiv ℝ f z e) x v = iteratedFDeriv ℝ 2 f x ![v, e] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- The increment, its derivative and its directional second derivatives at a point are measurable
for any `σ`-algebra which sees the increment at every point. -/
theorem IsFlowDriver.stronglyMeasurable_jets (h : IsFlowDriver P 𝓕 s₀ Λ V) (u u' : ℝ≥0)
    {m : MeasurableSpace Ω}
    (hm : ∀ y, StronglyMeasurable[m] fun ω => V u' ω y - V u ω y)
    (y e : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[m] (fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) ∧
      StronglyMeasurable[m]
        (fun ω => fderiv ℝ (fun w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e) y) := by
  have h1 : ∀ y, StronglyMeasurable[m] fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y :=
    fun y => measurable_fderiv_comp (m := m)
      (fun ω => (h.contDiff_increment u u' ω).of_le (by norm_num)) hm measurable_const
  refine ⟨h1 y, measurable_fderiv_comp (m := m)
    (f := fun ω w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e) (fun ω => ?_)
    (fun w => (ContinuousLinearMap.apply ℝ _ e).continuous.comp_stronglyMeasurable (h1 w))
    measurable_const⟩
  exact ((h.contDiff_increment u u' ω).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const

/-- Norm bound for the difference of directional second derivatives at two points. -/
private theorem flowDriver_norm_second_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (x y e : E) :
    ‖fderiv ℝ (fun z => fderiv ℝ f z e) x - fderiv ℝ (fun z => fderiv ℝ f z e) y‖ ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ * ‖e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [sub_apply, flowDriver_fderiv_fderiv_apply hf, flowDriver_fderiv_fderiv_apply hf,
    ← sub_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem flowDriver_norm_second_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (x e : E) :
    ‖fderiv ℝ (fun z => fderiv ℝ f z e) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [flowDriver_fderiv_fderiv_apply hf]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem flowDriver_norm_iteratedFDeriv_succ_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (n : ℕ) (x y : E) :
    ‖iteratedFDeriv ℝ (n + 1) f x - iteratedFDeriv ℝ (n + 1) f y‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ f) y‖ := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
  exact LinearIsometryEquiv.dist_map _ _ _

private theorem flowDriver_norm_iteratedFDeriv_zero_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]

private theorem flowDriver_lintegral_le {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    {X : Ω → E} {Y : Ω → ℝ} {c : ℝ} (e : ∀ ω, ‖X ω‖ ≤ Y ω)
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

/-- Moments of the jets of an increment of order `≤ 2`, at one point and between two points, for the
exponents `m = 2` and `m = q`. -/
theorem IsFlowDriver.exists_lintegral_jet_le [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (q : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, m = 2 ∨ m = q → ∀ u u', s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ x y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖V u' ω x - V u ω x‖ₑ ^ m ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) ∧
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) x‖ₑ ^ m ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) ∧
      ∫⁻ ω, ‖fun i : Fin d => fderiv ℝ (fun w => fderiv ℝ (fun z => V u' ω z - V u ω z) w
            (EuclideanSpace.single i 1)) x‖ₑ ^ m ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) ∧
      ∫⁻ ω, ‖(V u' ω x - V u ω x) - (V u' ω y - V u ω y)‖ₑ ^ m ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) * ‖x - y‖ ^ m) ∧
      ∫⁻ ω, ‖fderiv ℝ (fun z => V u' ω z - V u ω z) x -
            fderiv ℝ (fun z => V u' ω z - V u ω z) y‖ₑ ^ m ∂P ≤
          ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) * ‖x - y‖ ^ m) := by
  have one : ∀ m : ℕ, ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ u u', s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ n ≤ 2, Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x‖ ^ m) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x‖ ^ m ∂P ≤
          c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) ∧
      ∀ n ≤ 2, Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
          iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ m) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
            iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ m ∂P ≤
          c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) * ‖x - y‖ ^ m := by
    intro m
    obtain ⟨c₁, h₁⟩ := h.moment m
    obtain ⟨c₂, h₂⟩ := h.integral_norm_jet_sub_rpow_le m
    refine ⟨max c₁ c₂, fun c hc u u' hu huu' hu' x y => ⟨fun n hn => ?_, fun n hn => ?_⟩⟩
    · have := h₁ n (hn.trans (by norm_num)) u u' x hu huu' hu'
      refine ⟨this.1, this.2.trans ?_⟩
      gcongr
      exact (le_max_left _ _).trans hc
    · have := h₂ n hn u u' x y hu huu' hu'
      refine ⟨this.1, this.2.trans ?_⟩
      gcongr
      exact (le_max_right _ _).trans hc
  obtain ⟨a, h2⟩ := one 2
  obtain ⟨e, hq⟩ := one q
  refine ⟨max (max a e) 0, le_max_right _ _, fun m hm u u' hu huu' hu' x y => ?_⟩
  have H : (∀ n ≤ 2,
        Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x‖ ^ m) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x‖ ^ m ∂P ≤
          max (max a e) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) ∧
      ∀ n ≤ 2, Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
          iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ m) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
            iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ m ∂P ≤
          max (max a e) 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) * ‖x - y‖ ^ m := by
    rcases hm with rfl | rfl
    · exact h2 _ ((le_max_left _ _).trans (le_max_left _ _)) u u' hu huu' hu' x y
    · exact hq _ ((le_max_right _ _).trans (le_max_left _ _)) u u' hu huu' hu' x y
  have hf2 : ∀ ω, ContDiff ℝ 2 fun z => V u' ω z - V u ω z := fun ω =>
    (h.contDiff_increment u u' ω).of_le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (flowDriver_lintegral_le (fun ω => (norm_iteratedFDeriv_zero (𝕜 := ℝ)).ge)
      (H.1 0 (by norm_num)).1 (H.1 0 (by norm_num)).2)
  · exact (flowDriver_lintegral_le (fun ω => (norm_iteratedFDeriv_one (𝕜 := ℝ) _).ge)
      (H.1 1 (by norm_num)).1 (H.1 1 (by norm_num)).2)
  · refine (flowDriver_lintegral_le (fun ω => ?_) (H.1 2 le_rfl).1 (H.1 2 le_rfl).2)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    simpa using flowDriver_norm_second_le (hf2 ω) x (EuclideanSpace.single i 1)
  · exact (flowDriver_lintegral_le
      (fun ω => (flowDriver_norm_iteratedFDeriv_zero_sub (fun z => V u' ω z - V u ω z) x y).ge)
      (H.2 0 (by norm_num)).1 (H.2 0 (by norm_num)).2)
  · refine (flowDriver_lintegral_le (fun ω => ?_)
      (H.2 1 (by norm_num)).1 (H.2 1 (by norm_num)).2)
    rw [flowDriver_norm_iteratedFDeriv_succ_sub, flowDriver_norm_iteratedFDeriv_zero_sub]

/-- If `E g(y) = 0` at every point and `y ↦ Dg(y)` is Lipschitz in `L¹`, then `E Dg(x) = 0`. -/
private theorem flowDriver_integral_fderiv_eq_zero [IsFiniteMeasure P]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : Ω → EuclideanSpace ℝ (Fin d) → G} (hg : ∀ ω, ContDiff ℝ 1 (g ω))
    (hgm : ∀ y, StronglyMeasurable fun ω => g ω y)
    (hint : ∀ y, Integrable (fun ω => g ω y) P) (h0 : ∀ y, ∫ ω, g ω y ∂P = 0)
    (hD : ∀ y, Integrable (fun ω => fderiv ℝ (g ω) y) P) {C : ℝ}
    (hlip : ∀ x y, ∫ ω, ‖fderiv ℝ (g ω) x - fderiv ℝ (g ω) y‖ ∂P ≤ C * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, fderiv ℝ (g ω) x ∂P = 0 := by
  ext v
  set H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] G :=
    fun y => ∫ ω, fderiv ℝ (g ω) y ∂P with hH
  have hHc : Continuous H := by
    refine (LipschitzWith.of_dist_le' (K := C) fun a e => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, hH]
    simp only
    rw [← integral_sub (hD a) (hD e)]
    exact (norm_integral_le_integral_norm _).trans (hlip a e)
  have hγ : Continuous fun s : ℝ => x + s • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hφ : Continuous fun s : ℝ => H (x + s • v) v := (hHc.comp hγ).clm_apply continuous_const
  have hzero : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, H (x + s • v) v = 0 := by
    intro t
    set f : ℝ → Ω → G := fun s ω => fderiv ℝ (g ω) (x + s • v) v with hf
    have hfm : StronglyMeasurable (Function.uncurry f) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω => (((hg ω).continuous_fderiv one_ne_zero).comp hγ).clm_apply continuous_const)
        (fun s => (ContinuousLinearMap.apply ℝ G v).continuous.comp_stronglyMeasurable
          (measurable_fderiv_comp hg hgm measurable_const))
    have hfi : ∀ s, Integrable (f s) P := fun s =>
      (ContinuousLinearMap.apply ℝ G v).integrable_comp (hD _)
    have hprod : Integrable (Function.uncurry f)
        ((volume.restrict (Set.uIoc 0 t)).prod P) := by
      refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨.of_forall hfi, ?_⟩
      have hb : Continuous fun s : ℝ =>
          ((∫ ω, ‖fderiv ℝ (g ω) x‖ ∂P) + C * ‖x + s • v - x‖) * ‖v‖ :=
        (continuous_const.add (continuous_const.mul (hγ.sub continuous_const).norm)).mul
          continuous_const
      refine Integrable.mono' (hb.integrableOn_uIoc)
        hfm.norm.integral_prod_right.aestronglyMeasurable (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
      have hdiff : Integrable (fun ω => ‖fderiv ℝ (g ω) (x + s • v) - fderiv ℝ (g ω) x‖) P :=
        ((hD _).sub (hD _)).norm
      calc ∫ ω, ‖Function.uncurry f (s, ω)‖ ∂P
          ≤ ∫ ω, (‖fderiv ℝ (g ω) x‖ +
              ‖fderiv ℝ (g ω) (x + s • v) - fderiv ℝ (g ω) x‖) * ‖v‖ ∂P := by
            refine integral_mono (hfi s).norm (((hD x).norm.add hdiff).mul_const _) fun ω => ?_
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            exact norm_le_norm_add_norm_sub' _ _
        _ ≤ _ := by
            rw [integral_mul_const, integral_add (hD x).norm hdiff]
            gcongr
            exact hlip _ _
    have happ : ∀ s : ℝ, H (x + s • v) v = ∫ ω, f s ω ∂P := fun s =>
      ContinuousLinearMap.integral_apply (hD _) v
    simp only [happ]
    rw [intervalIntegral_integral_swap hprod]
    have hftc : ∀ ω, ∫ s in (0 : ℝ)..t, f s ω = g ω (x + t • v) - g ω x := fun ω => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g ω (x + s • v))]
      · simp
      · intro s _
        have hline : HasDerivAt (fun s : ℝ => x + s • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        exact ((hg ω).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
      · exact ((((hg ω).continuous_fderiv one_ne_zero).comp hγ).clm_apply
          continuous_const).intervalIntegrable _ _
    simp only [hftc]
    rw [integral_sub (hint _) (hint _), h0, h0, sub_zero]
  have hder := intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 0)
    hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  simp only [hzero] at hder
  have := hder.unique (hasDerivAt_const (0 : ℝ) (0 : G))
  rw [zero_smul, add_zero, hH] at this
  simpa [ContinuousLinearMap.integral_apply (hD x)] using this

/-- The increment of a flow driver, its derivative and its directional second derivatives are
integrable and centred. -/
theorem IsFlowDriver.integral_jets_eq_zero [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    (Integrable (fun ω => V u' ω x - V u ω x) P ∧ ∫ ω, (V u' ω x - V u ω x) ∂P = 0) ∧
    (Integrable (fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) x) P ∧
      ∫ ω, fderiv ℝ (fun z => V u' ω z - V u ω z) x ∂P = 0) ∧
    ∀ e : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω =>
        fderiv ℝ (fun w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e) x) P ∧
      ∫ ω, fderiv ℝ (fun w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e) x ∂P = 0 := by
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hjm := h.stronglyMeasurable_jets u u' hfm
  have hf2 : ∀ ω, ContDiff ℝ 2 fun z => V u' ω z - V u ω z := fun ω =>
    (h.contDiff_increment u u' ω).of_le (by norm_num)
  obtain ⟨c₁, h₁⟩ := h.moment 1
  obtain ⟨c₂, h₂⟩ := h.integral_norm_jet_sub_rpow_le 1
  have hmom := fun n hn y => (h₁ n hn u u' y hu huu' hu').1
  have i0 : ∀ y, Integrable (fun ω => V u' ω y - V u ω y) P := fun y => by
    refine (integrable_norm_iff (hfm y).aestronglyMeasurable).1
      ((hmom 0 (by norm_num) y).congr (.of_forall fun ω => ?_))
    simp only [pow_one, norm_iteratedFDeriv_zero]
  have i1 : ∀ y, Integrable (fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) P := fun y => by
    refine (integrable_norm_iff (hjm y 0).1.aestronglyMeasurable).1
      ((hmom 1 (by norm_num) y).congr (.of_forall fun ω => ?_))
    simp only [pow_one, norm_iteratedFDeriv_one]
  have i2 : ∀ e y, Integrable (fun ω =>
      fderiv ℝ (fun w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e) y) P := fun e y => by
    refine ((hmom 2 (by norm_num) y).mul_const ‖e‖).mono' (hjm y e).2.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    simpa only [pow_one] using flowDriver_norm_second_le (hf2 ω) y e
  have z0 : ∀ y, ∫ ω, (V u' ω y - V u ω y) ∂P = 0 := fun y => h.centred u u' y hu huu' hu'
  have z1 : ∀ y, ∫ ω, fderiv ℝ (fun z => V u' ω z - V u ω z) y ∂P = 0 := by
    refine flowDriver_integral_fderiv_eq_zero
      (fun ω => (h.contDiff_increment u u' ω).of_le (by norm_num)) hfm i0 z0 i1
      (C := c₂ * ((u' - u : ℝ≥0) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) fun a e => ?_
    have := (h₂ 1 (by norm_num) u u' a e hu huu' hu').2
    simp only [flowDriver_norm_iteratedFDeriv_succ_sub, flowDriver_norm_iteratedFDeriv_zero_sub,
      pow_one] at this
    simpa only [pow_one] using this
  refine ⟨⟨i0 x, z0 x⟩, ⟨i1 x, z1 x⟩, fun e => ⟨i2 e x, ?_⟩⟩
  refine flowDriver_integral_fderiv_eq_zero
    (g := fun ω w => fderiv ℝ (fun z => V u' ω z - V u ω z) w e)
    (fun ω => ((h.contDiff_increment u u' ω).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const)
    (fun y => (ContinuousLinearMap.apply ℝ _ e).continuous.comp_stronglyMeasurable (hjm y e).1)
    (fun y => (ContinuousLinearMap.apply ℝ _ e).integrable_comp (i1 y))
    (fun y => ?_) (i2 e)
    (C := c₂ * ((u' - u : ℝ≥0) : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * ‖e‖) (fun a b => ?_) x
  · rw [← ContinuousLinearMap.integral_apply (i1 y), z1 y, zero_apply]
  · have h2 := h₂ 2 le_rfl u u' a b hu huu' hu'
    simp only [pow_one] at h2
    refine (integral_mono ((i2 e a).sub (i2 e b)).norm (h2.1.mul_const ‖e‖)
      fun ω => flowDriver_norm_second_sub_le (hf2 ω) a b e).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right h2.2 (norm_nonneg e)).trans_eq ?_
    ring

end MatrixChaos
