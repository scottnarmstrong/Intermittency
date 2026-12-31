module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Driver.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Two-point bounds for the jets of a flow driver

The `q`-th moment of the difference of the `n`-jets (`n ≤ 2`) of an increment at two points is of
order `(u' - u)^{q/2} |x - y|^q`: the mean value theorem along the segment, Jensen's inequality, and
the moment bound of order `n + 1` (`sections/07-pf-composition.tex:3`: the local characteristics
have all derivatives bounded).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Mean value inequality along a segment, in `L^q` form. -/
private theorem flowDriver_norm_sub_pow_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f)
    (x y : E) (q : ℕ) :
    ‖f x - f y‖ ^ q ≤
      (∫ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + θ • (x - y))‖ ^ q) * ‖x - y‖ ^ q := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hγ : Continuous fun θ : ℝ => y + θ • (x - y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous fun θ : ℝ => fderiv ℝ f (y + θ • (x - y)) :=
    (hf.continuous_fderiv one_ne_zero).comp hγ
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun g hg => hg.integrableOn_Ioc
  have hsub : f x - f y = ∫ θ in (0 : ℝ)..1, fderiv ℝ f (y + θ • (x - y)) (x - y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => f (y + θ • (x - y)))]
    · simp
    · intro θ _
      have hline : HasDerivAt (fun θ : ℝ => y + θ • (x - y)) (x - y) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (x - y)).const_add y
      exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hline
    · exact (hD.clm_apply continuous_const).intervalIntegrable _ _
  have h1 : ‖f x - f y‖ ≤
      (∫ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + θ • (x - y))‖) * ‖x - y‖ := by
    rw [hsub, intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hint _ (hD.norm.mul continuous_const))
      (.of_forall fun θ => ContinuousLinearMap.le_opNorm _ _)
  have h2 : (∫ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + θ • (x - y))‖) ^ q ≤
      ∫ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + θ • (x - y))‖ ^ q :=
    (convexOn_pow q).map_integral_le (continuous_pow q).continuousOn isClosed_Ici
      (.of_forall fun θ => norm_nonneg _) (hint _ hD.norm) (hint _ (hD.norm.pow q))
  calc ‖f x - f y‖ ^ q
      ≤ ((∫ θ in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + θ • (x - y))‖) * ‖x - y‖) ^ q := by gcongr
    _ ≤ _ := by rw [mul_pow]; gcongr

/-- Two-point jet bounds from the moment bound of one order higher. -/
theorem IsFlowDriver.integral_norm_jet_sub_rpow_le {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (q : ℕ) :
    ∃ C : ℝ, ∀ n ≤ 2, ∀ u u' x y, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
        iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) x -
          iteratedFDeriv ℝ n (fun z => V u' ω z - V u ω z) y‖ ^ q ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) * ‖x - y‖ ^ q := by
  obtain ⟨C, hC⟩ := h.moment q
  refine ⟨C, fun n hn u u' x y hu huu' hu' => ?_⟩
  set f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ω z => V u' ω z - V u ω z with hfdef
  have hf : ∀ ω, ContDiff ℝ 3 (f ω) := fun ω => (h.smooth u' ω).sub (h.smooth u ω)
  have hfm : ∀ z, StronglyMeasurable fun ω => f ω z := fun z =>
    ((h.measurable u' z).sub (h.measurable u z)).stronglyMeasurable
  have hn1 : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hn
  have hn0 : (n : WithTop ℕ∞) ≤ 3 := le_trans (by exact_mod_cast Nat.le_succ n) hn1
  have hjet : ∀ z, StronglyMeasurable fun ω => iteratedFDeriv ℝ n (f ω) z := fun z =>
    measurable_jet_comp hf hfm hn0 measurable_const
  set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ => y + θ • (x - y) with hγ
  set J : ℝ → Ω → ℝ := fun θ ω => ‖iteratedFDeriv ℝ (n + 1) (f ω) (γ θ)‖ ^ q with hJ
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hJm : StronglyMeasurable (Function.uncurry J) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => ((((hf ω).continuous_iteratedFDeriv hn1).comp
        (continuous_const.add (continuous_id.smul continuous_const))).norm.pow q))
      (fun θ => (measurable_jet_comp hf hfm hn1 measurable_const).norm.pow q)
  have hmom := fun θ => hC (n + 1) (Nat.succ_le_succ hn) u u' (γ θ) hu huu' hu'
  have hprod : Integrable (Function.uncurry J) (ν.prod P) := by
    refine (integrable_prod_iff hJm.aestronglyMeasurable).2
      ⟨.of_forall fun θ => (hmom θ).1, ?_⟩
    refine Integrable.of_bound hJm.norm.integral_prod_right.aestronglyMeasurable
      (C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) (.of_forall fun θ => ?_)
    have hnorm : ∀ ω, ‖Function.uncurry J (θ, ω)‖ = J θ ω := fun ω =>
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)
    simp only [hnorm]
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => pow_nonneg (norm_nonneg _) q)]
    exact (hmom θ).2
  have hpt : ∀ ω, ‖iteratedFDeriv ℝ n (f ω) x - iteratedFDeriv ℝ n (f ω) y‖ ^ q ≤
      (∫ θ, J θ ω ∂ν) * ‖x - y‖ ^ q := fun ω => by
    have hg : ContDiff ℝ 1 (iteratedFDeriv ℝ n (f ω)) :=
      (hf ω).iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hn1)
    simpa only [norm_fderiv_iteratedFDeriv] using flowDriver_norm_sub_pow_le hg x y q
  have hH : Integrable (fun ω => (∫ θ, J θ ω ∂ν) * ‖x - y‖ ^ q) P :=
    hprod.integral_prod_right.mul_const _
  have hL : Integrable
      (fun ω => ‖iteratedFDeriv ℝ n (f ω) x - iteratedFDeriv ℝ n (f ω) y‖ ^ q) P := by
    refine hH.mono' (((hjet x).sub (hjet y)).norm.pow q).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
    exact hpt ω
  refine ⟨hL, (integral_mono hL hH hpt).trans ?_⟩
  rw [integral_mul_const, ← integral_integral_swap hprod]
  gcongr
  calc ∫ θ, ∫ ω, J θ ω ∂P ∂ν ≤ ∫ _, C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) ∂ν :=
        integral_mono hprod.integral_prod_left (integrable_const _) fun θ => (hmom θ).2
    _ = C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by simp

end MatrixChaos
