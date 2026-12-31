module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Smooth.SegmentIntegral

/-!
# `C¹` versions on `{s ≤ t} × ℝ^d` from smooth approximants

Smooth approximants converge in `L¹`, with their derivatives, to limits satisfying a Kolmogorov bound in `(s, t, x)`.
The limits have a version continuous on `{s ≤ t} × ℝ^d` whose second component is the spatial derivative of the first.
The Kolmogorov theorem is applied on `ℝ^(d+2)` after composing with a Lipschitz retraction onto `{0 ≤ s ≤ t}`, and
the derivative is identified by passing the segment identity of the approximants to the limit.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixChaos

/-- The defect of the segment identity for `G`, `K` is controlled by the errors of one smooth approximant `F`, `J`. -/
private theorem kolmC1_lintegral_defect_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {G : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hFd : ∀ ω x, HasFDerivAt (F ω) (J ω x) x) (hJc : ∀ ω, Continuous (J ω)) (hKc : ∀ ω, Continuous (K ω))
    (hFm : ∀ x, Measurable fun ω => F ω x) (hGm : ∀ x, Measurable fun ω => G ω x)
    (x v : EuclideanSpace ℝ (Fin d))
    (hdiff : Measurable fun z : ℝ × Ω => ‖J z.2 (x + z.1 • v) - K z.2 (x + z.1 • v)‖ₑ) :
    ∫⁻ ω, ‖G ω (x + v) - G ω x - ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v‖ₑ ∂P ≤
      (∫⁻ ω, ‖F ω (x + v) - G ω (x + v)‖ₑ ∂P) + (∫⁻ ω, ‖F ω x - G ω x‖ₑ ∂P) +
        (∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ ω, ‖J ω (x + θ • v) - K ω (x + θ • v)‖ₑ ∂P) * ‖v‖ₑ := by
  have hline : Continuous fun θ : ℝ => x + θ • v := by fun_prop
  have hpt (ω) : ‖G ω (x + v) - G ω x - ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v‖ₑ ≤
      ‖F ω (x + v) - G ω (x + v)‖ₑ + ‖F ω x - G ω x‖ₑ +
        (∫⁻ θ in Ioc (0 : ℝ) 1, ‖J ω (x + θ • v) - K ω (x + θ • v)‖ₑ) * ‖v‖ₑ := by
    have hJi : Continuous fun θ : ℝ => J ω (x + θ • v) v := ((hJc ω).comp hline).clm_apply continuous_const
    have hKi : Continuous fun θ : ℝ => K ω (x + θ • v) v := ((hKc ω).comp hline).clm_apply continuous_const
    have hftc : ∫ θ in (0 : ℝ)..1, J ω (x + θ • v) v = F ω (x + v) - F ω x := by
      have hder (θ : ℝ) : HasDerivAt (fun θ : ℝ => F ω (x + θ • v)) (J ω (x + θ • v) v) θ := by
        have hl : HasDerivAt (fun θ : ℝ => x + θ • v) v θ := by
          simpa using ((hasDerivAt_id θ).smul_const v).const_add x
        exact (hFd ω _).comp_hasDerivAt θ hl
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) (hJi.intervalIntegrable _ _)]
      simp
    have hsplit : G ω (x + v) - G ω x - ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v =
        -(F ω (x + v) - G ω (x + v)) + (F ω x - G ω x) +
          ∫ θ in (0 : ℝ)..1, (J ω (x + θ • v) - K ω (x + θ • v)) v := by
      simp only [sub_apply]
      rw [intervalIntegral.integral_sub (hJi.intervalIntegrable _ _) (hKi.intervalIntegrable _ _), hftc]
      abel
    rw [hsplit]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans_eq (by rw [enorm_neg])) ?_)
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_mul_const' _ _ enorm_ne_top]
    exact lintegral_mono fun θ => (J ω (x + θ • v) - K ω (x + θ • v)).le_opENorm v
  refine (lintegral_mono hpt).trans_eq ?_
  have h1 : Measurable fun ω => ‖F ω (x + v) - G ω (x + v)‖ₑ := ((hFm _).sub (hGm _)).enorm
  have h2 : Measurable fun ω => ‖F ω x - G ω x‖ₑ := ((hFm _).sub (hGm _)).enorm
  have h3 : Measurable (Function.uncurry fun ω (θ : ℝ) => ‖J ω (x + θ • v) - K ω (x + θ • v)‖ₑ) := by
    change Measurable ((fun z : ℝ × Ω => ‖J z.2 (x + z.1 • v) - K z.2 (x + z.1 • v)‖ₑ) ∘ Prod.swap)
    exact hdiff.comp measurable_swap
  rw [lintegral_add_left (h1.add h2 : Measurable fun ω => _ + _), lintegral_add_left h1,
    lintegral_mul_const' _ _ enorm_ne_top, lintegral_lintegral_swap h3.aemeasurable]

/-- The segment identity of smooth approximants passes to `L¹` limits of the functions and their derivatives. -/
private theorem kolmC1_ae_segment_identity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℕ → Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {G : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hFd : ∀ k ω x, HasFDerivAt (F k ω) (J k ω x) x) (hJc : ∀ k ω, Continuous (J k ω))
    (hKc : ∀ ω, Continuous (K ω)) (hFm : ∀ k x, Measurable fun ω => F k ω x)
    (hJm : ∀ k x, Measurable fun ω => J k ω x) (hGm : ∀ x, Measurable fun ω => G ω x)
    (hKm : ∀ x, Measurable fun ω => K ω x)
    (hF : ∀ x, Tendsto (fun k => ∫⁻ ω, ‖F k ω x - G ω x‖ₑ ∂P) atTop (𝓝 0))
    (hJ : ∀ x, Tendsto (fun k => ∫⁻ ω, ‖J k ω x - K ω x‖ₑ ∂P) atTop (𝓝 0))
    (x v : EuclideanSpace ℝ (Fin d)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hJb : ∀ k, ∀ θ ∈ Ioc (0 : ℝ) 1, ∫⁻ ω, ‖J k ω (x + θ • v)‖ₑ ∂P ≤ C) :
    ∀ᵐ ω ∂P, G ω (x + v) - G ω x = ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v := by
  have hline : Continuous fun θ : ℝ => x + θ • v := by fun_prop
  have hJ2 (k) : Measurable (Function.uncurry fun (θ : ℝ) ω => J k ω (x + θ • v)) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (θ : ℝ) ω => J k ω (x + θ • v)) (fun ω => (hJc k ω).comp hline)
      fun _ => (hJm k _).stronglyMeasurable).measurable
  have hK2 : Measurable (Function.uncurry fun (θ : ℝ) ω => K ω (x + θ • v)) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (θ : ℝ) ω => K ω (x + θ • v)) (fun ω => (hKc ω).comp hline)
      fun _ => (hKm _).stronglyMeasurable).measurable
  have hdiff (k) : Measurable fun z : ℝ × Ω => ‖J k z.2 (x + z.1 • v) - K z.2 (x + z.1 • v)‖ₑ :=
    ((hJ2 k).sub hK2).enorm
  have hKb : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫⁻ ω, ‖K ω (x + θ • v)‖ₑ ∂P ≤ C := by
    intro θ hθ
    refine ge_of_tendsto' (by simpa using (hJ (x + θ • v)).const_add C) fun k => ?_
    refine le_trans ?_ (add_le_add_left (hJb k θ hθ) _)
    rw [← lintegral_add_left (hJm k _).enorm]
    refine lintegral_mono fun ω => ?_
    calc ‖K ω (x + θ • v)‖ₑ = ‖J k ω (x + θ • v) - (J k ω (x + θ • v) - K ω (x + θ • v))‖ₑ := by
          rw [sub_sub_cancel]
      _ ≤ _ := enorm_sub_le
  -- the derivative errors, integrated along the segment, tend to zero
  have hseg : Tendsto (fun k => ∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ ω, ‖J k ω (x + θ • v) - K ω (x + θ • v)‖ₑ ∂P)
      atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun k θ => ∫⁻ ω, ‖J k ω (x + θ • v) - K ω (x + θ • v)‖ₑ ∂P) (f := fun _ => 0)
      (fun _ => C + C) (fun k => (hdiff k).lintegral_prod_right') (fun k => by
        refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
        refine le_trans (lintegral_mono fun ω => enorm_sub_le) ?_
        rw [lintegral_add_left (hJm k _).enorm]
        exact add_le_add (hJb k θ hθ) (hKb θ hθ))
      (by simp [hC]) (ae_of_all _ fun θ => hJ _)
    simpa using this
  have hΔm : Measurable fun ω => G ω (x + v) - G ω x - ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v := by
    refine ((hGm _).sub (hGm _)).sub ?_
    simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have : StronglyMeasurable (Function.uncurry fun ω (θ : ℝ) => K ω (x + θ • v) v) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous.measurable.comp
        (hK2.comp measurable_swap)).stronglyMeasurable
    exact this.integral_prod_right.measurable
  have hbound (k) := kolmC1_lintegral_defect_le (P := P) (F := F k) (J := J k) (hFd k) (hJc k) hKc (hFm k) hGm
    x v (hdiff k)
  have hzero : ∫⁻ ω, ‖G ω (x + v) - G ω x - ∫ θ in (0 : ℝ)..1, K ω (x + θ • v) v‖ₑ ∂P = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ hbound)
    simpa using ((hF (x + v)).add (hF x)).add (ENNReal.Tendsto.mul_const hseg (Or.inr enorm_ne_top))
  filter_upwards [(lintegral_eq_zero_iff hΔm.enorm).1 hzero] with ω hω
  exact sub_eq_zero.1 (enorm_eq_zero.1 hω)

/-- Approximants `F k`, `C¹` in `x` with continuous derivative `J k`, converge in `L¹` to `Flim`, `Jlim` at every
`(s, t, x)` with `s ≤ t`; the limits satisfy a Kolmogorov bound in `(s, t, x)` with exponent `p > 2 (d + 2)` and `J k` is
locally bounded in `L²`. Then there are versions of `Flim`, `Jlim`, continuous on `{s ≤ t} × ℝ^d` for every `ω`, the
second being the spatial derivative of the first. The a.e. measurability `hmlim` of the limits cannot be dropped:
the lower integrals in `hconv` do not give it. -/
theorem exists_C1_version_of_approx {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℕ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℕ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Flim : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Jlim : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hFd : ∀ k s t ω x, HasFDerivAt (F k s t ω) (J k s t ω x) x) (hJc : ∀ k s t ω, Continuous (J k s t ω))
    (hm : ∀ k s t x, Measurable (fun ω => F k s t ω x) ∧ Measurable (fun ω => J k s t ω x))
    (hmlim : ∀ s t x, s ≤ t →
      AEMeasurable (fun ω => Flim s t ω x) P ∧ AEMeasurable (fun ω => Jlim s t ω x) P)
    (hconv : ∀ s t x, s ≤ t → Tendsto (fun k => ∫⁻ ω, ‖F k s t ω x - Flim s t ω x‖ₑ ∂P) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫⁻ ω, ‖J k s t ω x - Jlim s t ω x‖ₑ ∂P) atTop (𝓝 0))
    {p : ℝ} (hp : 2 * ((d : ℝ) + 2) < p)
    (hmom : ∀ Λ : ℝ≥0, ∃ M : ℝ≥0, ∀ s t s' t' : ℝ≥0, s ≤ t → s' ≤ t' → t ≤ Λ → t' ≤ Λ →
      ∀ x x' : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ∫⁻ ω, ‖Flim s t ω x - Flim s' t' ω x'‖ₑ ^ p ∂P + ∫⁻ ω, ‖Jlim s t ω x - Jlim s' t' ω x'‖ₑ ^ p ∂P ≤
        M * (edist s s' ^ (p / 2) + edist t t' ^ (p / 2) + edist x x' ^ p))
    (hJb : ∀ Λ : ℝ≥0, ∃ M : ℝ≥0, ∀ k s t x, t ≤ Λ → ‖x‖ ≤ Λ → ∫⁻ ω, ‖J k s t ω x‖ₑ ^ 2 ∂P ≤ M) :
    ∃ (Fbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Jbar : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ s t x, Measurable fun ω => Fbar s t ω x) ∧ (∀ s t x, Measurable fun ω => Jbar s t ω x) ∧
      (∀ ω, ContinuousOn (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Fbar q.1 q.2.1 ω q.2.2)
        {q | q.1 ≤ q.2.1}) ∧
      (∀ ω, ContinuousOn (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Jbar q.1 q.2.1 ω q.2.2)
        {q | q.1 ≤ q.2.1}) ∧
      (∀ ω s t, s ≤ t → ∀ x, HasFDerivAt (Fbar s t ω) (Jbar s t ω x) x) ∧
      ∀ s t x, s ≤ t → (fun ω => Fbar s t ω x) =ᵐ[P] (fun ω => Flim s t ω x) ∧
        (fun ω => Jbar s t ω x) =ᵐ[P] fun ω => Jlim s t ω x := by
  classical
  -- measurable representatives of the pair of limits
  have hpair (s t x) (h : s ≤ t) : AEMeasurable (fun ω => (Flim s t ω x, Jlim s t ω x)) P :=
    (hmlim s t x h).1.prodMk (hmlim s t x h).2
  let H : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω →
      EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun s t x => if h : s ≤ t then (hpair s t x h).mk _ else 0
  have hHm (s t x) : Measurable (H s t x) := by
    by_cases h : s ≤ t
    · simp only [H, dite_eq_left_of_eq_true (eq_true h)]
      exact (hpair s t x h).measurable_mk
    · simp only [H, dite_eq_right_of_eq_false (eq_false h)]
      exact measurable_const
  have hHae (s t x) (h : s ≤ t) : H s t x =ᵐ[P] fun ω => (Flim s t ω x, Jlim s t ω x) := by
    simp only [H, dite_eq_left_of_eq_true (eq_true h)]
    exact (hpair s t x h).ae_eq_mk.symm
  -- the Lipschitz retraction of `ℝ^(d+2)` onto `{0 ≤ s ≤ t} × ℝ^d`
  let σ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0 := fun y => (y 0).toNNReal
  let τ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0 := fun y => max (y 0).toNNReal (y 1).toNNReal
  let ξ : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin d) :=
    fun y => WithLp.toLp 2 fun i => y i.succ.succ
  have hστ (y) : σ y ≤ τ y := le_max_left _ _
  have hcoord (i : Fin (d + 2)) : LipschitzWith 1 fun y : EuclideanSpace ℝ (Fin (d + 2)) => (y i).toNNReal := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal', dist_eq_norm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (PiLp.norm_apply_le (y - z) i)
  have hσ : LipschitzWith 1 σ := hcoord 0
  have hτ : LipschitzWith 1 τ := by
    have h := (hcoord 0).max (hcoord 1)
    rwa [max_self] at h
  have hξnorm (y z) : ‖ξ y - ξ z‖ ≤ ‖y - z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ (fun i : Fin (d + 2) => ‖(y - z) i‖ ^ 2),
      Fin.sum_univ_succ (fun i : Fin (d + 1) => ‖(y - z) i.succ‖ ^ 2), ← add_assoc]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hξ : LipschitzWith 1 ξ := LipschitzWith.of_dist_le_mul fun y z => by
    simpa [dist_eq_norm] using hξnorm y z
  have hbdd (R : ℝ≥0) (y : EuclideanSpace ℝ (Fin (d + 2))) (hy : ‖y‖ ≤ R) : τ y ≤ R ∧ ‖ξ y‖ ≤ R := by
    have hc (i) : (y i).toNNReal ≤ R :=
      Real.toNNReal_le_iff_le_coe.2 ((le_abs_self _).trans ((PiLp.norm_apply_le y i).trans hy))
    refine ⟨max_le (hc 0) (hc 1), le_trans ?_ hy⟩
    have h0 : ξ 0 = 0 := by ext i; simp [ξ]
    simpa [h0] using hξnorm y 0
  -- Kolmogorov on `ℝ^(d+2)`
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hq : ((d + 2 : ℕ) : ℝ) < p / 2 := by push_cast; linarith
  obtain ⟨Y, hYm, hYc, hYae⟩ := Kolmogorov.exists_continuous_modification_euclidean (P := P) (n := d + 2)
    (X := fun y => H (σ y) (τ y) (ξ y)) (fun y => hHm _ _ _) hp0 hq (by
      intro R
      obtain ⟨M, hM⟩ := hmom R
      refine ⟨M * (2 + (2 * R) ^ (p / 2)), fun y hy z hz => ?_⟩
      have hxy := hHae _ _ (ξ y) (hστ y)
      have hxz := hHae _ _ (ξ z) (hστ z)
      have hA : AEMeasurable (fun ω => ‖Flim (σ y) (τ y) ω (ξ y) - Flim (σ z) (τ z) ω (ξ z)‖ₑ ^ p) P :=
        (((hmlim _ _ _ (hστ y)).1.sub (hmlim _ _ _ (hστ z)).1).enorm).pow_const p
      have hle : ∫⁻ ω, ‖H (σ y) (τ y) (ξ y) ω - H (σ z) (τ z) (ξ z) ω‖ₑ ^ p ∂P ≤
          ∫⁻ ω, ‖Flim (σ y) (τ y) ω (ξ y) - Flim (σ z) (τ z) ω (ξ z)‖ₑ ^ p ∂P +
            ∫⁻ ω, ‖Jlim (σ y) (τ y) ω (ξ y) - Jlim (σ z) (τ z) ω (ξ z)‖ₑ ^ p ∂P := by
        rw [← lintegral_add_left' hA]
        refine lintegral_mono_ae ?_
        filter_upwards [hxy, hxz] with ω h1 h2
        rw [h1, h2, Prod.mk_sub_mk, enorm_eq_nnnorm, Prod.nnnorm_def, ENNReal.coe_max,
          (ENNReal.monotone_rpow_of_nonneg hp0.le).map_max]
        exact max_le le_self_add le_add_self
      refine hle.trans ((hM _ _ _ _ (hστ y) (hστ z) (hbdd R y hy).1 (hbdd R z hz).1 _ _
        (hbdd R y hy).2 (hbdd R z hz).2).trans ?_)
      have hLip {α : Type} [PseudoEMetricSpace α] {f : EuclideanSpace ℝ (Fin (d + 2)) → α} (hf : LipschitzWith 1 f) :
          edist (f y) (f z) ≤ edist y z := by simpa using hf y z
      have hD : edist y z ≤ ((2 * R : ℝ≥0) : ℝ≥0∞) := by
        rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        rw [NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
        exact add_le_add hy hz
      have h3 : edist (ξ y) (ξ z) ^ p ≤ ((2 * R : ℝ≥0) : ℝ≥0∞) ^ (p / 2) * edist y z ^ (p / 2) := by
        refine (ENNReal.rpow_le_rpow (hLip hξ) hp0.le).trans ?_
        conv_lhs => rw [← add_halves p, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hD (by positivity)) _
      rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_ofNat,
        ENNReal.coe_rpow_of_nonneg _ (by positivity : 0 ≤ p / 2), add_mul, two_mul]
      exact mul_le_mul_right (add_le_add (add_le_add (ENNReal.rpow_le_rpow (hLip hσ) (by positivity))
        (ENNReal.rpow_le_rpow (hLip hτ) (by positivity))) h3) _)
  -- the version on `(s, t, x)`
  let ι : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => WithLp.toLp 2 (Fin.cons (q.1 : ℝ) (Fin.cons (q.2.1 : ℝ) fun i => q.2.2 i))
  have hι : Continuous ι := by
    refine (PiLp.continuous_toLp 2 _).comp (Continuous.finCons (by fun_prop) (Continuous.finCons (by fun_prop) ?_))
    exact (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_snd)
  let Z := fun (q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d)) (ω : Ω) => Y (ι q) ω
  have hZm (q) : Measurable (Z q) := hYm.comp (measurable_id.prodMk measurable_const)
  have hZc (ω) : Continuous fun q => Z q ω := (hYc ω).comp hι
  have hZae (s t x) (h : s ≤ t) : Z (s, t, x) =ᵐ[P] fun ω => (Flim s t ω x, Jlim s t ω x) := by
    have h1 : σ (ι (s, t, x)) = s := by simp [σ, ι]
    have h2 : τ (ι (s, t, x)) = t := by
      change max (s : ℝ).toNNReal (t : ℝ).toNNReal = t
      rw [Real.toNNReal_coe, Real.toNNReal_coe, max_eq_right h]
    have h3 : ξ (ι (s, t, x)) = x := by ext i; simp [ξ, ι]
    refine (hYae (ι (s, t, x))).trans ?_
    simp only [h1, h2, h3]
    exact hHae s t x h
  -- the segment identity holds almost surely on a countable dense set of data, hence everywhere
  let S : Set (ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {q | q.1 ≤ q.2.1}
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  let Φ := fun (q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (ω : Ω) =>
    (Z (q.1, q.2.1, q.2.2.1 + q.2.2.2) ω).1 - (Z (q.1, q.2.1, q.2.2.1) ω).1
  let Ψ := fun (q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (ω : Ω) =>
    ∫ θ in (0 : ℝ)..1, (Z (q.1, q.2.1, q.2.2.1 + θ • q.2.2.2) ω).2 q.2.2.2
  have hΦm (q) : Measurable (Φ q) := (hZm _).fst.sub (hZm _).fst
  have hΨm (q) : Measurable (Ψ q) := by
    simp only [Ψ, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (θ : ℝ) ω => (Z (q.1, q.2.1, q.2.2.1 + θ • q.2.2.2) ω).2 q.2.2.2) (fun ω => ?_)
      fun θ => ?_).integral_prod_left'.measurable
    · exact ((hZc ω).comp (by fun_prop)).snd.clm_apply continuous_const
    · exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) q.2.2.2).continuous.measurable.comp
        (hZm _).snd).stronglyMeasurable
  let good : Set Ω := {ω | ∀ q ∈ D, Φ q ω = Ψ q ω}
  have hgoodm : MeasurableSet good := by
    have : good = ⋂ q ∈ D, {ω | Φ q ω = Ψ q ω} := by ext; simp [good]
    rw [this]
    exact MeasurableSet.biInter hDc fun q _ => measurableSet_eq_fun (hΦm q) (hΨm q)
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := by
    refine (ae_ball_iff hDc).2 fun q hq => ?_
    obtain ⟨s, t, x, v⟩ := q
    have hst : s ≤ t := hDS hq
    obtain ⟨M, hM⟩ := hJb (max t (‖x‖₊ + ‖v‖₊))
    refine kolmC1_ae_segment_identity (P := P) (F := fun k => F k s t) (J := fun k => J k s t)
      (G := fun ω y => (Z (s, t, y) ω).1) (K := fun ω y => (Z (s, t, y) ω).2) (fun k => hFd k s t)
      (fun k => hJc k s t) (fun ω => ((hZc ω).comp (by fun_prop)).snd) (fun k y => (hm k s t y).1)
      (fun k y => (hm k s t y).2) (fun y => (hZm _).fst) (fun y => (hZm _).snd) (fun y => ?_) (fun y => ?_)
      x v (C := 1 + M) (by simp) (fun k θ hθ => ?_)
    · refine (hconv s t y hst).1.congr fun k => lintegral_congr_ae ?_
      filter_upwards [hZae s t y hst] with ω hω
      rw [hω]
    · refine (hconv s t y hst).2.congr fun k => lintegral_congr_ae ?_
      filter_upwards [hZae s t y hst] with ω hω
      rw [hω]
    · have hnorm : ‖x + θ • v‖ ≤ (max t (‖x‖₊ + ‖v‖₊) : ℝ≥0) := by
        refine le_trans ?_ (NNReal.coe_le_coe.2 (le_max_right _ _))
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
        exact mul_le_of_le_one_left (norm_nonneg v) hθ.2
      have hsq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
        rcases le_total a 1 with h | h
        · exact h.trans le_self_add
        · exact (le_self_pow h two_ne_zero).trans le_add_self
      refine (lintegral_mono fun ω => hsq _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      exact add_le_add le_rfl (hM k s t _ (le_max_left _ _) hnorm)
  have hidentity : ∀ ω ∈ good, ∀ s t x v, s ≤ t →
      (Z (s, t, x + v) ω).1 - (Z (s, t, x) ω).1 = ∫ θ in (0 : ℝ)..1, (Z (s, t, x + θ • v) ω).2 v := by
    intro ω hω s t x v hst
    have hΦc : Continuous fun q => Φ q ω :=
      ((hZc ω).comp (by fun_prop)).fst.sub ((hZc ω).comp (by fun_prop)).fst
    have hΨc : Continuous fun q => Ψ q ω := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact ((hZc ω).comp (by fun_prop)).snd.clm_apply (by fun_prop)
    have hcl : closure D ⊆ {q | Φ q ω = Ψ q ω} :=
      closure_minimal hω (isClosed_eq hΦc hΨc)
    exact hcl (hSD (show (s, t, x, v) ∈ S from hst))
  -- redefine as the identity off the good event
  refine ⟨fun s t ω x => if ω ∈ good then (Z (s, t, x) ω).1 else x,
    fun s t ω x => if ω ∈ good then (Z (s, t, x) ω).2 else ContinuousLinearMap.id ℝ _,
    fun s t x => Measurable.ite hgoodm (hZm _).fst measurable_const,
    fun s t x => Measurable.ite hgoodm (hZm _).snd measurable_const, fun ω => ?_, fun ω => ?_,
    fun ω s t hst x => ?_, fun s t x hst => ⟨?_, ?_⟩⟩
  · by_cases hω : ω ∈ good
    · simp only [ite_eq_left hω]
      exact (hZc ω).fst.continuousOn
    · simp only [ite_eq_right hω]
      exact (continuous_snd.comp continuous_snd).continuousOn
  · by_cases hω : ω ∈ good
    · simp only [ite_eq_left hω]
      exact (hZc ω).snd.continuousOn
    · simp only [ite_eq_right hω]
      exact continuousOn_const
  · by_cases hω : ω ∈ good
    · simp only [ite_eq_left hω]
      rw [← hasFDerivWithinAt_univ]
      refine hasFDerivWithinAt_euclidean.2 fun i => ?_
      rw [hasFDerivWithinAt_univ]
      have hc : Continuous fun y => (Z (s, t, y) ω).2 := ((hZc ω).comp (by fun_prop)).snd
      refine Fields.Smooth.hasFDerivAt_of_segment_integral (f := fun y => (Z (s, t, y) ω).1 i)
        (D := fun y => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (Z (s, t, y) ω).2)
        (continuous_const.clm_comp hc) (fun y v => ?_) x
      have hi : IntervalIntegrable (fun θ : ℝ => (Z (s, t, y + θ • v) ω).2 v) volume 0 1 :=
        ((hc.comp (by fun_prop : Continuous fun θ : ℝ => y + θ • v)).clm_apply
          continuous_const).intervalIntegrable _ _
      have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (hidentity ω hω s t y v hst)
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at h
      exact h
    · simp only [ite_eq_right hω]
      exact hasFDerivAt_id x
  · filter_upwards [hgood, hZae s t x hst] with ω hω h
    simp only [ite_eq_left hω, h]
  · filter_upwards [hgood, hZae s t x hst] with ω hω h
    simp only [ite_eq_left hω, h]

end MatrixChaos
