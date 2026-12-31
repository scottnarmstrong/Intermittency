module

public import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Invariance.ViscousMeasure
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Markov.Deterministic
import SpontaneousStochasticity.Reversal.EndpointUniqueness
import SpontaneousStochasticity.Reversal.Mean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Lebesgue invariance at each sample of a supplied inviscid locus -/

public section

namespace SpontaneousStochasticity.Invariance

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open LimitSelection Resolvent Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem diss_pairing_tendsto {V : ℕ → Vec d → PathLaw d} {L : Vec d → PathLaw d}
    (hV : ∀ n, Measurable (V n))
    (hL : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, g x * (∫ w, f (w t) ∂(V n x).toMeasure))
      atTop (𝓝 (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure))) := by
  let F := f.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖f‖)
  · intro n
    let Q := Markov.selectedPathKernel (V n) (hV n)
    exact (g.continuous.stronglyMeasurable.mul
      (F.continuous.stronglyMeasurable.integral_kernel (κ := Q))).aestronglyMeasurable
  · exact (g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (V n x).toMeasure) (C := ‖f‖)
        (ae_of_all _ fun w : ContinuousPath (Vec d) => f.norm_coe_le_norm (w t)))
  · exact ae_of_all _ fun x => (tendsto_const_nhds (x := g x)).mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).tendsto (L x) |>.comp (hL x))

private theorem diss_endpoint_locally_finite (K : Kernel (Vec d) (Vec d)) [IsMarkovKernel K] :
    IsFiniteMeasureOnCompacts ((volume : Measure (Vec d)) ⊗ₘ K) := by
  refine ⟨fun S hS => ?_⟩
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  have hc := hS.image (continuous_fst : Continuous (Prod.fst : Vec d × Vec d → Vec d))
  calc
    μ S ≤ μ (Prod.fst ⁻¹' (Prod.fst '' S)) := measure_mono (subset_preimage_image _ _)
    _ = μ.fst (Prod.fst '' S) := (Measure.map_apply measurable_fst hc.measurableSet).symm
    _ = volume (Prod.fst '' S) := by rw [Measure.fst_compProd]
    _ < ⊤ := hc.measure_lt_top

private theorem diss_endpoint_path_pairing (L : Vec d → PathLaw d) (hL : Measurable L)
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    let K := (Markov.selectedPathKernel L hL).map (ContinuousPath.eval t)
    (∫ z, g z.1 * f z.2 ∂((volume : Measure (Vec d)) ⊗ₘ K)) =
      ∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure) := by
  intro K
  let : IsMarkovKernel K :=
    Kernel.IsMarkovKernel.map _ (ContinuousPath.continuous_eval t).measurable
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  have hfst : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hi : Integrable (fun z : Vec d × Vec d => g z.1 * f z.2) μ := by
    refine ((hfst.integrable_comp_of_integrable
      (g.continuous.integrable_of_hasCompactSupport hg)).norm.mul_const ‖f‖).mono'
        ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z.2) (norm_nonneg _)
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ y, g x * f y ∂K x) = g x * (∫ w, f (w t) ∂(L x).toMeasure)
  rw [integral_const_mul, Kernel.map_apply _ (ContinuousPath.continuous_eval t).measurable,
    Markov.selectedPathKernel_apply,
    integral_map (ContinuousPath.continuous_eval t).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

private theorem diss_invariance_of_compact_pairing
    {L R : Vec d → PathLaw d} (hL : Measurable L) (hR : Measurable R)
    (hpair : ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure)) :
    Interfaces.Invariance.hasDissipationLebesgueInvariance L := by
  intro t f hf
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  let K := (Markov.selectedPathKernel L hL).map (ContinuousPath.eval t)
  let J := (Markov.selectedPathKernel R hR).map (ContinuousPath.eval t)
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ he
  let : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ he
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  let ν := (volume : Measure (Vec d)) ⊗ₘ J
  let : IsFiniteMeasureOnCompacts μ := diss_endpoint_locally_finite K
  let : IsFiniteMeasureOnCompacts ν := diss_endpoint_locally_finite J
  let : IsFiniteMeasureOnCompacts (ν.map Prod.swap) :=
    Measure.IsFiniteMeasureOnCompacts.map ν (Homeomorph.prodComm (Vec d) (Vec d))
  have hswap : μ = ν.map Prod.swap := by
    apply Reversal.reversal_endpointMeasure_ext
    intro g a hg ha
    have htest : Continuous (fun z : Vec d × Vec d => g z.1 * a z.2) :=
      (g.continuous.comp continuous_fst).mul (a.continuous.comp continuous_snd)
    rw [integral_map measurable_swap.aemeasurable htest.aestronglyMeasurable]
    change (∫ z, g z.1 * a z.2 ∂μ) = ∫ z : Vec d × Vec d, g z.2 * a z.1 ∂ν
    have hmul (z : Vec d × Vec d) : g z.2 * a z.1 = a z.1 * g z.2 := mul_comm _ _
    simp_rw [hmul]
    exact (diss_endpoint_path_pairing L hL t a g hg).trans
      ((hpair t a g ha hg).trans (diss_endpoint_path_pairing R hR t g a ha).symm)
  have hstat : K ∘ₘ (volume : Measure (Vec d)) = volume := by
    rw [← Measure.snd_compProd]
    change μ.snd = volume
    rw [hswap, Measure.snd_map_swap, Measure.fst_compProd]
  calc
    (∫⁻ x, ∫⁻ w, f (w t) ∂(L x).toMeasure) = ∫⁻ x, ∫⁻ y, f y ∂K x := by
      apply lintegral_congr
      intro x
      rw [Kernel.map_apply _ he, Markov.selectedPathKernel_apply, lintegral_map hf he]
      rfl
    _ = ∫⁻ y, f y ∂(K ∘ₘ (volume : Measure (Vec d))) :=
      (Measure.lintegral_bind K.aemeasurable hf.aemeasurable).symm
    _ = ∫⁻ y, f y := by rw [hstat]

/-- Passing compact transition pairings to the limit for both signs yields
Borel invariance on the entire supplied locus (sections/11-dissipation.tex:32–36,49–51). -/
theorem dissInvarianceStmt_cond : Interfaces.Invariance.dissInvarianceStmt := by
  intro d hd gamma hg viscous
  refine ⟨diss_viscous_lebesgue_invariance hd hg, ?_⟩
  intro P A hreg L hL j
  have hvis := livePathLawFor_isViscousPathFamily hd hg
  have hB := measurable_isInviscidLimitFamily hd hg hvis hL
  have hmeas (i : A) : Measurable (L i) :=
    Measurable.subtype_mk (Reversal.measurable_reversal_toMeasure
      (hB.comp (measurable_const.prodMk measurable_id)))
  let s : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let j' : A := ⟨(killedNegateSample s).1, (hL.1 j.1).2 j.2⟩
  have hs : (⟨j'.1, hreg j'.2⟩ : OmegaReg d gamma) = killedNegateSample s := Subtype.ext rfl
  let nu (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_selection_viscosity tendsto_one_div_add_atTop_nhds_zero_nat
  apply diss_invariance_of_compact_pairing (hmeas j) (hmeas j')
  intro t f g hf hg'
  have hconv (i : A) (a b : Vec d →ᵇ ℝ) (hb : HasCompactSupport b) :=
    diss_pairing_tendsto
      (fun n => ((hvis ⟨i.1, hreg i.2⟩ (nu n)).1.choose_spec).1)
      (fun x => (isSelectedPathLaw_of_isInviscidLimitFamily hd hg hvis hL i x).comp hnu)
      t a b hb
  have hleft := hconv j f g hg'
  have hright := hconv j' g f hf
  exact tendsto_nhds_unique hleft (hright.congr fun n => by
    rw [hs]
    exact (diss_viscous_duality_compact_pairing hd hg s (nu n) t f g hf hg').symm)

end SpontaneousStochasticity.Invariance
