module

public import SpontaneousStochasticity.Brown.InteriorMollified
public import SpontaneousStochasticity.Brown.SmoothStopped
import SpontaneousStochasticity.Brown.StoppingGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The stopped identity for interior Dirichlet tests

Mollify the equation, apply the smooth stopped identity on an interior
domain, and pass to the limit at the bounded stop and in the time integral.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem brownian_stopped_interval_tendsto {V : Set (Vec d)} (hV : IsOpen V)
    (p : ContinuousPath (Vec d)) (hp : p 0 ∈ V) (t : NNReal)
    {lam : ℝ} (hlam : 0 ≤ lam) {F : ℕ → Vec d → ℝ} {f : Vec d → ℝ} {M : ℝ}
    (hF : ∀ n, Measurable (F n)) (hM : ∀ n x, ‖F n x‖ ≤ M)
    (hlim : ∀ x ∈ closure V, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    let S := ContinuousPath.exitTimeTrunc V t p
    Tendsto (fun n => ∫ s in (0 : ℝ)..(S : ℝ),
      Real.exp (-lam * s) * F n (p (Real.toNNReal s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..(S : ℝ), Real.exp (-lam * s) * f (p (Real.toNNReal s)))) := by
  intro S
  simp_rw [intervalIntegral.integral_of_le S.coe_nonneg]
  have hev : Measurable (fun s : ℝ => p (Real.toNNReal s)) :=
    p.continuous.measurable.comp measurable_real_toNNReal
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro n
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      ((hF n).comp hev)).aestronglyMeasurable
  · exact integrableOn_const (measure_Ioc_lt_top.ne)
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0)
      (b := (S : ℝ)))] with s hs
    rw [norm_mul]
    exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam hs.1.le) (hM _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0)
      (b := (S : ℝ)))] with s hs
    have hsS : Real.toNNReal s ≤ S := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact (hlim _ (brownian_mem_closure_of_le_exitTimeTrunc V hV p hp t _ hsS)).const_mul _

private theorem brownian_indicator_locallyIntegrable {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) {g : Vec d → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M) :
    (∀ x, ‖Q.indicator g x‖ ≤ M) ∧ LocallyIntegrable (Q.indicator g) volume := by
  have hbound (x : Vec d) : ‖Q.indicator g x‖ ≤ M := by
    by_cases h : x ∈ Q
    · simpa only [indicator_of_mem h] using hb x
    · simpa only [indicator_of_notMem h, norm_zero] using hM
  exact ⟨hbound, (memLp_top_of_bound (hg.indicator hQ).aestronglyMeasurable M
    (Eventually.of_forall hbound)).locallyIntegrable (by simp)⟩

/-- The expected discounted identity at the exit of any domain separated
from the boundary of the weak Dirichlet equation. -/
theorem brownian_weak_stopped_interior
    {Q V : Set (Vec d)} (hQ : IsOpen Q) (hQc : IsCompact (closure Q)) (hV : IsOpen V)
    (δ : Set.Ioi (0 : ℝ)) (hmargin : ∀ y ∈ closure V, closedBall y δ.1 ⊆ Q)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {w f : Vec d → ℝ} (hwm : Measurable w) (hfm : Measurable f)
    (hwc : ContinuousOn w Q) (hfc : ContinuousOn f Q)
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ y, ‖w y‖ ≤ M) (hfM : ∀ y, ‖f y‖ ≤ M)
    (u : H1Function Q)
    (hu : IsScalarForcedWeakSolution (fun _ => sigma.1 • (1 : Mat d)) Q
      (fun y => f y - lam * u.toFun y) u)
    (hw : u.toFun =ᵐ[volume.restrict Q] w) (t : NNReal) (x : V) :
    let S := ContinuousPath.exitTimeTrunc V t
    w x.1 =
      ∫ p, Real.exp (-lam * (S p : ℝ)) * w (p (S p)) +
        (∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) * f (p (Real.toNNReal s)))
          ∂(brownianPathLaw sigma x.1).toMeasure := by
  intro S
  let mu := (brownianPathLaw sigma x.1).toMeasure
  let W n := brownianMollify δ n (Q.indicator w)
  let F n := brownianMollify δ n (Q.indicator f)
  have hVQ : closure V ⊆ Q := fun y hy => hmargin y hy (mem_closedBall_self δ.property.le)
  obtain ⟨hwB, hwI⟩ := brownian_indicator_locallyIntegrable hQ.measurableSet hwm hM hwM
  obtain ⟨hfB, hfI⟩ := brownian_indicator_locallyIntegrable hQ.measurableSet hfm hM hfM
  have hW (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (W n) := brownianMollify_contDiff δ n hwI
  have hF (n : ℕ) : Measurable (F n) := (brownianMollify_contDiff δ n hfI).continuous.measurable
  have hWc (n : ℕ) : HasCompactSupport (W n) := by
    apply brownianMollify_hasCompactSupport
    exact hQc.of_isClosed_subset isClosed_closure (closure_mono support_indicator_subset)
  have hWb (n : ℕ) (y : Vec d) : ‖W n y‖ ≤ M := brownianMollify_norm_le δ n hwB y
  have hFb (n : ℕ) (y : Vec d) : ‖F n y‖ ≤ M := brownianMollify_norm_le δ n hfB y
  have happrox {g : Vec d → ℝ} (hg : Measurable g) (hc : ContinuousOn g Q) (y : Vec d)
      (hy : y ∈ closure V) :
      Tendsto (fun n => brownianMollify δ n (Q.indicator g) y) atTop (𝓝 (g y)) := by
    have hyQ := hVQ hy
    have hm : ∀ᶠ z in 𝓝 y, z ∈ Q := hQ.mem_nhds hyQ
    have he : g =ᶠ[𝓝 y] Q.indicator g :=
      hm.mono fun _ hz => (indicator_of_mem hz _).symm
    have hcont : ContinuousAt (Q.indicator g) y :=
      (hc.continuousAt (hQ.mem_nhds hyQ)).congr he
    simpa only [indicator_of_mem hyQ] using brownianMollify_tendsto δ
      (hg.indicator hQ.measurableSet).aestronglyMeasurable hcont
  have hStop := ContinuousPath.isStoppingTime_exitTimeTrunc V hV t
  have hSm := ContinuousPath.measurable_of_isStoppingTime S hStop
  have hSe := ContinuousPath.measurable_eval_stoppingTime_borel S hStop
  have hA : ∀ᵐ p ∂mu, p 0 ∈ V :=
    (brownianPathLaw_ae_start sigma x.1).mono fun _ hp => by rw [hp]; exact x.property
  let J (g h : Vec d → ℝ) (p : ContinuousPath (Vec d)) :=
    Real.exp (-lam * (S p : ℝ)) * g (p (S p)) +
      ∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) * h (p (Real.toNNReal s))
  have hJ (n : ℕ) : W n x.1 = ∫ p, J (W n) (F n) p ∂mu := by
    refine (brownian_stopped_discounted_laplacian sigma (W n) (hW n) (hWc n)
      lam S hStop (ContinuousPath.exitTimeTrunc_le V t) x.1).trans (integral_congr_ae ?_)
    filter_upwards [hA] with p hp
    unfold J
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (S p).coe_nonneg] at hs
    have hsS : Real.toNNReal s ≤ S p := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hy := brownian_mem_closure_of_le_exitTimeTrunc V hV p hp t _ hsS
    dsimp only [W, F]
    rw [brownianMollify_shifted_equation hQ hu hw hfI hwI δ n _ (hmargin _ hy)]
  have hE : Tendsto (fun n => ∫ p, J (W n) (F n) p ∂mu) atTop (𝓝 (∫ p, J w f p ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + (t : ℝ) * M)
    · intro n
      have hExp : Measurable (fun p => Real.exp (-lam * (S p : ℝ))) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_coe_nnreal_real.comp hSm))
      exact ((hExp.mul ((hW n).continuous.measurable.comp hSe)).add
        (brownian_measurable_stopped_interval (hF n) lam S hSm)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with p
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam (S p).coe_nonneg) (hWb n _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · exact brownian_bounded_stopped_interval hlam hM (hFb n) p
          (ContinuousPath.exitTimeTrunc_le V t p)
    · filter_upwards [hA] with p hp
      have hy : p (S p) ∈ closure V :=
        brownian_mem_closure_of_le_exitTimeTrunc V hV p hp t (S p) le_rfl
      exact ((happrox hwm hwc _ hy).const_mul _).add
        (brownian_stopped_interval_tendsto hV p hp t hlam hF hFb (happrox hfm hfc))
  exact tendsto_nhds_unique (happrox hwm hwc _ (subset_closure x.property))
    (hE.congr (fun n => (hJ n).symm))

end SpontaneousStochasticity.Brown
