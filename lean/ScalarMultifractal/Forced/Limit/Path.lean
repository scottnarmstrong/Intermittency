module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Energyform.LaplacePairing
import SpontaneousStochasticity.PathModulus.CompactPathLimit

/-!
# The discounted path functional and its limit as `ν ↓ 0`

`sections/14-forced.tex:13-16, 45`. For a bounded continuous `f` the functional
`Θ(w) = ∫₀^∞ e^{-λt} f(w_t) dt` is bounded and continuous on the paths, and `E^x Θ` is the path
Laplace transform `energyform_pathLaplace`. If the viscous laws converge locally uniformly to `L`,
then `E^x_ν Θ → E^x Θ` locally uniformly in `x` for the full limit `ν ↓ 0`, and `E^x Θ` is a version
of the `L²` resolvent `(e.fo.repr)`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace MarkovProcess MarkovProcess.Semigroup Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces
  SpontaneousStochasticity.Energyform
open scoped BoundedContinuousFunction Topology Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `Θ(w) = ∫₀^∞ e^{-λt} f(w_t) dt` is a bounded continuous function of the path. -/
private theorem exists_discounted_functional (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    ∃ Θ : ContinuousPath (Vec d) →ᵇ ℝ, ∀ w,
      Θ w = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * f (w t.toNNReal) := by
  have hI : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam : ℝ) * t) * ‖f‖) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
  have hb (w : ContinuousPath (Vec d)) (t : ℝ) :
      ‖Real.exp (-(lam : ℝ) * t) * f (w t.toNNReal)‖ ≤ Real.exp (-(lam : ℝ) * t) * ‖f‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le
  have hc : Continuous fun w : ContinuousPath (Vec d) ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * f (w t.toNNReal) := by
    refine continuous_of_dominated (fun w ↦ ?_)
      (fun w ↦ .of_forall (hb w)) hI (.of_forall fun t ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by
        have := w.continuous
        fun_prop)
    · exact continuous_const.mul (f.continuous.comp (ContinuousPath.continuous_eval _))
  exact ⟨.ofNormedAddCommGroup _ hc _ fun w ↦ norm_integral_le_of_norm_le hI (.of_forall (hb w)),
    fun w ↦ rfl⟩

/-- `E^x Θ` depends continuously on the law: it is a continuous function `G` of the path law. -/
theorem exists_continuous_pathLaplace (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    ∃ G : PathLaw d → ℝ, Continuous G ∧
      ∀ (L : Vec d → PathLaw d) x, energyform_pathLaplace L ⊤ lam f x = G (L x) := by
  obtain ⟨Θ, hΘ⟩ := exists_discounted_functional lam f
  refine ⟨fun Q ↦ ∫ w, Θ w ∂Q.toMeasure,
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction Θ,
    fun L x ↦ ?_⟩
  simp only [energyform_pathLaplace_eq_occupation, hΘ]

/-- The limit of the viscous laws is continuous in the starting point. -/
theorem continuous_of_selectedCompactUniform (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} {L : Vec d → PathLaw d} (hL : Markov.selectedCompactUniform hd hγ j L)
      : Continuous L :=
  (PathModulus.pathModulus_continuous_and_compact_test_limit hd hγ j L hL).1

/-- Locally uniform convergence of the viscous laws, for the full limit `ν ↓ 0`, gives locally
uniform convergence of every continuous function of the law. -/
theorem tendstoLocallyUniformly_of_selectedCompactUniform (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} {L : Vec d → PathLaw d} (hL : Markov.selectedCompactUniform hd hγ j L)
    {G : PathLaw d → ℝ} (hG : Continuous G) :
    TendstoLocallyUniformly (fun ν x ↦ G (Viscous.livePathLawFor hd hγ j ν x)) (fun x ↦ G (L x))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  have hLc : Continuous L := continuous_of_selectedCompactUniform hd hγ hL
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have h1 : Tendsto (fun y : {v : ℝ // 0 < v} × Vec d ↦ e (L y.2))
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (e (L x))) :=
    ((e.continuous.comp hLc).tendsto x).comp tendsto_snd
  have h2 : Tendsto (fun y : {v : ℝ // 0 < v} × Vec d ↦ e (Viscous.livePathLawFor hd hγ j y.1 y.2))
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (e (L x))) := by
    refine h1.congr_dist (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨δ, hδ, h⟩ := hL K hK ε hε
    filter_upwards
      [prod_mem_prod (preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))) hKx]
      with y hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact h y.1 hy.1 y.2 hy.2
  have hG' : Tendsto (G ∘ e.symm) (𝓝 (e (L x))) (𝓝 (G (L x))) := by
    simpa using (hG.comp e.symm.continuous).tendsto (e (L x))
  refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
  simpa using (hG'.comp h1).dist (hG'.comp h2)

/-- `(e.fo.repr)`: the path Laplace transform `x ↦ E^x Θ` is a version of the `L²` resolvent of
`f`. -/
theorem resolvent_ae_eq_pathLaplace {L : Vec d → PathLaw d} (hL : Measurable L)
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))))
    (hS : Invariance.isWholeSpacePathSemigroup L S) (lam : PositiveShift) (f : Vec d →ᵇ ℝ)
    (F : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (hF : ⇑f =ᵐ[volume] ⇑F) :
    S.resolvent lam F =ᵐ[volume] energyform_pathLaplace L ⊤ lam f := by
  have hm := measurable_energyform_pathLaplace L hL ⊤ lam f
  have h1 : LocallyIntegrable (⇑(S.resolvent lam F)) (volume : Measure (Vec d)) := by
    have h : MemLp (⇑(S.resolvent lam F)) 2 (volume : Measure (Vec d)) := by
      simpa only [Measure.restrict_univ] using Lp.memLp (S.resolvent lam F)
    exact h.locallyIntegrable (by norm_num)
  have h2 : LocallyIntegrable (energyform_pathLaplace L ⊤ lam f) (volume : Measure (Vec d)) :=
    (memLp_top_of_bound hm.aestronglyMeasurable _
      (.of_forall (norm_energyform_pathLaplace_le L ⊤ lam f))).locallyIntegrable le_top
  refine ae_eq_of_integral_contDiff_smul_eq h1 h2 fun g hg hgc ↦ ?_
  have h := energyform_resolvent_path_pairing L hL S hS lam f F hF
    (⟨g, hg, hgc, subset_univ _⟩ : 𝓓((⊤ : Opens (Vec d)), ℝ))
  rw [energyform_testL2_pairing] at h
  simp only [mul_comm (S.resolvent lam F _)] at h
  exact h

end ScalarMultifractal.Forced
