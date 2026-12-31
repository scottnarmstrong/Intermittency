module

public import SpontaneousStochasticity.Brown.InteriorStopped
import SpontaneousStochasticity.Brown.StoppingGeometry
import SpontaneousStochasticity.Exitcont.Continuity
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The stopped Dirichlet identity on the whole cube

The exit times from smaller concentric cubes increase to the cube exit.
Bounded time permits dominated convergence at the terminal point and in
the occupation term.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory
open Filter Set Metric Topology
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem brownianExitTimeTrunc_eq_min (Q : Set (Vec d)) (t : NNReal)
    (p : ContinuousPath (Vec d)) :
    ContinuousPath.exitTimeTrunc Q t p =
      (min (ContinuousPath.exitTime Q p) (t : ℝ≥0∞)).toNNReal := by
  have he : (ContinuousPath.exitTimeTrunc Q t p : ℝ≥0∞) =
      min (ContinuousPath.exitTime Q p) (t : ℝ≥0∞) :=
    ContinuousPath.coe_exitTimeTrunc Q t p
  exact (ENNReal.toNNReal_coe _).symm.trans (congrArg ENNReal.toNNReal he)

private theorem brownianExitTimeTrunc_tendsto_left (z : Vec d) (r : ℝ)
    (t : NNReal) (p : ContinuousPath (Vec d)) :
    Tendsto (fun a : ℝ => ContinuousPath.exitTimeTrunc (openCube z a) t p)
      (𝓝[<] r) (𝓝 (ContinuousPath.exitTimeTrunc (openCube z r) t p)) := by
  have h := (Exitcont.continuousWithinAt_cube_exitTime_left z p r).tendsto
  have hmin := h.min (tendsto_const_nhds (x := (t : ℝ≥0∞)))
  simp_rw [brownianExitTimeTrunc_eq_min]
  exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))).comp hmin

private theorem brownian_continuousOn_stopped_primitive {f : Vec d → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ContinuousPath (Vec d)) (t : NNReal) :
    ContinuousOn (fun s : ℝ => ∫ y in (0 : ℝ)..s,
      Real.exp (-lam * y) * f (p (Real.toNNReal y))) (Icc 0 (t : ℝ)) := by
  let g (y : ℝ) := Real.exp (-lam * y) * f (p (Real.toNNReal y))
  have hg : Measurable g :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (hf.comp (p.continuous.measurable.comp measurable_real_toNNReal))
  have hI : IntervalIntegrable g volume 0 (t : ℝ) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2
    refine Integrable.of_bound hg.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0)
      (b := (t : ℝ)))] with s hs
    change ‖Real.exp (-lam * s) * f (p (Real.toNNReal s))‖ ≤ M
    rw [norm_mul]
    exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam hs.1.le) (hM _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [uIcc_of_le t.coe_nonneg] using
    (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)

/-- The expected discounted identity at the bounded cube exit holds for a
continuous zero-trace Dirichlet representative. -/
theorem brownian_weak_stopped_cube
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {w f : Vec d → ℝ} (hwc : Continuous w) (hfm : Measurable f)
    (hfc : ContinuousOn f (openCube z r))
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ y, ‖w y‖ ≤ M) (hfM : ∀ y, ‖f y‖ ≤ M)
    (u : H1Function (openCube z r))
    (hu : IsScalarForcedWeakSolution (fun _ => sigma.1 • (1 : Mat d)) (openCube z r)
      (fun y => f y - lam * u.toFun y) u)
    (hw : u.toFun =ᵐ[volume.restrict (openCube z r)] w)
    (t : NNReal) (x : openCube z r) :
    let S := ContinuousPath.exitTimeTrunc (openCube z r) t
    w x.1 =
      ∫ p, Real.exp (-lam * (S p : ℝ)) * w (p (S p)) +
        (∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) * f (p (Real.toNNReal s)))
          ∂(brownianPathLaw sigma x.1).toMeasure := by
  intro S
  let Q := openCube z r
  let mu := (brownianPathLaw sigma x.1).toMeasure
  let St (a : ℝ) := ContinuousPath.exitTimeTrunc (openCube z a) t
  let J (a : ℝ) (p : ContinuousPath (Vec d)) :=
    Real.exp (-lam * (St a p : ℝ)) * w (p (St a p)) +
      ∫ s in (0 : ℝ)..(St a p : ℝ), Real.exp (-lam * s) * f (p (Real.toNNReal s))
  have hQ a := (Resolvent.killed_openCube_domain z a).isOpen
  have hQc := (Resolvent.killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  have hx : dist (x : Vec d) z < r / 2 := by
    simpa only [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr, mem_ball] using x.2
  have he : ∀ᶠ a in 𝓝[<] r, w x.1 = ∫ p, J a p ∂mu := by
    have haEvt : ∀ᶠ a in 𝓝[<] r, max 0 (2 * dist (x : Vec d) z) < a :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hr (by linarith)))
    filter_upwards [self_mem_nhdsWithin, haEvt] with a ha ha'
    have hpos : 0 < a := (le_max_left _ _).trans_lt ha'
    have ha'': a < r := ha
    let δ : Set.Ioi (0 : ℝ) := ⟨(r - a) / 4,
      div_pos (sub_pos.mpr ha'') (by norm_num)⟩
    have hxV : x.1 ∈ openCube z a := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hpos, mem_ball]
      have := (le_max_right 0 (2 * dist (x : Vec d) z)).trans_lt ha'
      linarith
    have hmargin (y : Vec d) (hy : y ∈ closure (openCube z a)) :
        closedBall y δ.1 ⊆ Q := by
      rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hpos,
        mem_closedBall] at hy
      intro q hq
      rw [mem_closedBall] at hq
      change q ∈ openCube z r
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr, mem_ball]
      exact (dist_triangle q y z).trans_lt (by dsimp only [δ] at hq; linarith)
    exact brownian_weak_stopped_interior (hQ r) hQc (hQ a) δ hmargin sigma hlam
      hwc.measurable hfm hwc.continuousOn hfc hM hwM hfM u hu hw t ⟨x.1, hxV⟩
  have htend : Tendsto (fun a => ∫ p, J a p ∂mu) (𝓝[<] r) (𝓝 (∫ p, J r p ∂mu)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M + (t : ℝ) * M)
    · apply Eventually.of_forall
      intro a
      have hStop := ContinuousPath.isStoppingTime_exitTimeTrunc (openCube z a) (hQ a) t
      have hSm := ContinuousPath.measurable_of_isStoppingTime (St a) hStop
      have hSe := ContinuousPath.measurable_eval_stoppingTime_borel (St a) hStop
      have hExp : Measurable (fun p => Real.exp (-lam * (St a p : ℝ))) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_coe_nnreal_real.comp hSm))
      exact ((hExp.mul (hwc.measurable.comp hSe)).add
        (brownian_measurable_stopped_interval hfm lam (St a) hSm)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro a
      filter_upwards with p
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam (St a p).coe_nonneg) (hwM _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · exact brownian_bounded_stopped_interval hlam hM hfM p
          (ContinuousPath.exitTimeTrunc_le (openCube z a) t p)
    · exact integrable_const _
    · apply Eventually.of_forall
      intro p
      have hS := brownianExitTimeTrunc_tendsto_left z r t p
      have hCo : Tendsto (fun a => (St a p : ℝ)) (𝓝[<] r) (𝓝 (St r p : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hS
      have hU := hwc.continuousAt.tendsto.comp (p.continuous.continuousAt.tendsto.comp hS)
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hCo.const_mul (-lam))
      have hmem a : (St a p : ℝ) ∈ Icc 0 (t : ℝ) :=
        ⟨(St a p).coe_nonneg, NNReal.coe_le_coe.mpr (ContinuousPath.exitTimeTrunc_le _ _ _)⟩
      have hPrim := (brownian_continuousOn_stopped_primitive hfm hfM hlam p t) _ (hmem r)
      have hInt := hPrim.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hCo
          (Eventually.of_forall hmem))
      exact (hExp.mul hU).add hInt
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) htend

end SpontaneousStochasticity.Brown
