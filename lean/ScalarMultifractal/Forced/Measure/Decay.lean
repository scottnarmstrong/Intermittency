module

public import SpontaneousStochasticity.Energyform.PathExhaustion
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Frozen.QuenchedPathSelection
import SpontaneousStochasticity.Energyform.LaplacePairing
import SpontaneousStochasticity.Invariance.Exhaustion

/-!
# The resolvent of a Feller path family vanishes at infinity and is conservative

`sections/14-forced.tex:13-16, 57`. For a strong Markov path family with a `C₀`-Feller semigroup
(the inviscid diffusion of SS Theorem 1.1) the function `x ↦ E^x ∫₀^∞ e^{-λt} g(ω_t) dt` tends to
`0` at infinity if `g ∈ C₀`, and it tends to `λ⁻¹` if `g` runs through functions with values in
`[0, 1]` which are finally `1` at every point.
-/

public section

open MeasureTheory Homogenization TopologicalSpace MarkovProcess MarkovProcess.Semigroup Filter Set
open SpontaneousStochasticity SpontaneousStochasticity.Energyform
  SpontaneousStochasticity.Invariance
open scoped BoundedContinuousFunction Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ} {L : Vec d → PathLaw d}

/-- Limits under the discounted time integral of the path transitions. -/
private theorem tendsto_pathLaplace {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hL : Measurable L)
    (lam : PositiveShift) (g : ι → Vec d →ᵇ ℝ) (x : ι → Vec d) {c : ℝ} (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ t : NNReal, Tendsto (fun i ↦ ∫ w, g i (w t) ∂(L (x i)).toMeasure) l (𝓝 c)) :
    Tendsto (fun i ↦ energyform_pathLaplace L ⊤ lam (g i) (x i)) l (𝓝 ((lam : ℝ)⁻¹ * c)) := by
  rw [← StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero lam.2,
    ← integral_mul_const]
  unfold energyform_pathLaplace
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ Real.exp (-(lam : ℝ) * t))
    (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ .of_forall fun t ↦ ?_)
    (exp_neg_integrableOn_Ioi 0 lam.2)
    (.of_forall fun t ↦ ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      ((measurable_dissipation_path_transition L hL ⊤ (g i)).comp
        (measurable_real_toNNReal.prodMk measurable_const))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((norm_dissipation_path_transition_le L ⊤ _ (g i) _).trans (hg i))
  · simp only [diss_path_transition_top]
    exact (h t.toNNReal).const_mul _

/-- **Decay at infinity** of the resolvent of a Feller path family, for a load in `C₀`. -/
theorem tendsto_pathLaplace_cocompact {K : SubMarkovKernelSemigroup (Vec d)}
    (hL : IsStrongMarkovPathFamily L K)
    (hK : K.IsFellerKernelSemigroup) (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (hg : ‖g‖ ≤ 1)
    (hg0 : Tendsto g (cocompact (Vec d)) (𝓝 0)) :
    Tendsto (energyform_pathLaplace L ⊤ lam g) (cocompact (Vec d)) (𝓝 0) := by
  have : (cocompact (Vec d)).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have h := tendsto_pathLaplace (l := cocompact (Vec d)) hL.1 lam (fun _ ↦ g) id (c := 0)
    (fun _ ↦ hg) fun t ↦ ?_
  · simpa only [mul_zero, id_eq] using h
  refine (hK.mapsC0 t ⟨⟨g, g.continuous⟩, hg0⟩).2.congr fun x ↦ ?_
  change ∫ y, g y ∂(K t x) = _
  rw [← hL.2.2.2.1 t x]
  exact integral_map (ContinuousPath.continuous_eval t).measurable.aemeasurable
    g.continuous.aestronglyMeasurable

/-- **Conservation** for the resolvent of a path family, along loads in `[0, 1]` which are finally
`1` everywhere. -/
theorem tendsto_pathLaplace_one (hL : Measurable L) (lam : PositiveShift) (g : ℕ → Vec d →ᵇ ℝ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hg1 : ∀ x, ∀ᶠ n in atTop, g n x = 1) (x : Vec d) :
    Tendsto (fun n ↦ energyform_pathLaplace L ⊤ lam (g n) x) atTop (𝓝 (lam : ℝ)⁻¹) := by
  have h := tendsto_pathLaplace (l := atTop) hL lam g (fun _ ↦ x) (c := 1) hg fun t ↦ ?_
  · simpa only [mul_one] using h
  have h1 : (1 : ℝ) = ∫ _w : ContinuousPath (Vec d), (1 : ℝ) ∂(L x).toMeasure := by simp
  rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ ((g n).continuous.comp (ContinuousPath.continuous_eval t)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ .of_forall fun w ↦ ((g n).norm_coe_le_norm _).trans (hg n)) (.of_forall fun w ↦ ?_)
  exact tendsto_const_nhds.congr' ((hg1 (w t)).mono fun n hn ↦ hn.symm)

end ScalarMultifractal.Forced
