module

public import SpontaneousStochasticity.Invariance.ViscousMeasure
public import SpontaneousStochasticity.Invariance.WholeSpaceL2
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-! # Viscous L² realization and killed subinvariance -/

public section

namespace SpontaneousStochasticity.Invariance

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory
open Resolvent Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The whole-space L² semigroup in sections/02-ideas.tex:352 and
sections/11-dissipation.tex:32–37, for the viscous process. -/
theorem diss_viscous_whole_space_semigroup (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! S, Interfaces.Invariance.isWholeSpacePathSemigroup (livePathLawFor hd hg j nu) S := by
  let L := livePathLawFor hd hg j nu
  obtain ⟨K, hK⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  apply diss_whole_space_path_semigroup_of_subinvariant hK
  intro t
  apply le_of_eq
  ext A hA
  let f : Vec d → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  change (volume : Measure (Vec d)).bind (K t) A = volume A
  rw [Measure.bind_apply hA (K t).aemeasurable]
  have hInv := diss_viscous_lebesgue_invariance hd hg j nu t f hf
  have he (x : Vec d) : (∫⁻ w, f (w t) ∂(L x).toMeasure) = K t x A := by
    calc
      (∫⁻ w, f (w t) ∂(L x).toMeasure) =
          ∫⁻ y, f y ∂((L x).toMeasure.map (ContinuousPath.eval t)) :=
        (lintegral_map hf (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable).symm
      _ = K t x A := by rw [hK.2.2.2.1 t x]; exact lintegral_indicator_one hA
  exact (lintegral_congr fun x => (he x).symm).trans (hInv.trans (lintegral_indicator_one hA))

/-- The spatial integral of the killed transition is subinvariant. The datum is
zero-extended from the open set and the path law is restricted to strict survival. -/
theorem diss_killed_lebesgue_subinvariance (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (G : TopologicalSpace.Opens (Vec d)) (t : ℝ≥0)
    (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    let L := livePathLawFor hd hg j nu
    (∫⁻ x in (G : Set (Vec d)), ∫⁻ w in {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime G w}, (G : Set (Vec d)).indicator f (w t)
        ∂(L x).toMeasure) ≤ ∫⁻ x in (G : Set (Vec d)), f x := by
  dsimp only
  refine (lintegral_mono fun x => lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  rw [diss_viscous_lebesgue_invariance hd hg j nu t _ (hf.indicator G.isOpen.measurableSet),
    lintegral_indicator G.isOpen.measurableSet]

private noncomputable abbrev DissipationL2 (d : ℕ) :=
  Lp ℝ 2 ((volume : Measure (Vec d)).restrict univ)

private theorem diss_dense_compact_representatives :
    Dense {f : DissipationL2 d | ∃ a : Vec d →ᵇ ℝ, HasCompactSupport a ∧
      (a : Vec d → ℝ) =ᵐ[volume] f} := by
  rw [Metric.dense_iff]
  intro f r hr
  have hr' : 0 < r / 2 := by positivity
  obtain ⟨g, hgSupp, hclose, hgCont, hgMem⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ne_of_gt (ENNReal.ofReal_pos.mpr hr'))
  let a := (⟨⟨g, hgCont⟩, hgSupp⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  let u := hgMem.toLp g
  refine ⟨u, ?_, a, hgSupp, ?_⟩
  · have hb : dist f u ≤ r / 2 := by
      rw [dist_eq_norm, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.coeFn_sub f u).trans (Filter.EventuallyEq.rfl.sub hgMem.coeFn_toLp))]
      exact ENNReal.toReal_le_of_le_ofReal hr'.le hclose
    rw [Metric.mem_ball, dist_comm]
    exact hb.trans_lt (by linarith only [hr])
  · exact hgMem.coeFn_toLp.symm.filter_mono
      (le_of_eq (congrArg ae (Measure.restrict_univ (μ := (volume : Measure (Vec d)))).symm))

private theorem diss_wholeSpace_adjoint_on_compact {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v})
    {S T : StronglyContinuousContractionSemigroup (DissipationL2 d)}
    (hS : Interfaces.Invariance.isWholeSpacePathSemigroup (livePathLawFor hd hg j nu) S)
    (hT : Interfaces.Invariance.isWholeSpacePathSemigroup
      (livePathLawFor hd hg (killedNegateSample j) nu) T)
    (t : ℝ≥0) (u v : DissipationL2 d) (f g : Vec d →ᵇ ℝ)
    (hf : HasCompactSupport f) (hg' : HasCompactSupport g)
    (hfu : (f : Vec d → ℝ) =ᵐ[volume] u) (hgv : (g : Vec d → ℝ) =ᵐ[volume] v) :
    inner ℝ v (S t u) = inner ℝ (T t v) u := by
  let L := livePathLawFor hd hg j nu
  let L' := livePathLawFor hd hg (killedNegateSample j) nu
  have hμ : ae ((volume : Measure (Vec d)).restrict univ) ≤ ae (volume : Measure (Vec d)) :=
    le_of_eq (congrArg ae Measure.restrict_univ)
  have heS := ((hS u).2 f f.continuous.measurable hfu t).filter_mono hμ
  have heT := ((hT v).2 g g.continuous.measurable hgv t).filter_mono hμ
  rw [L2.inner_def, L2.inner_def]
  calc
    (∫ x, inner ℝ (v x) (S t u x) ∂volume.restrict univ) =
        ∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure) ∂volume.restrict univ := by
      apply integral_congr_ae
      filter_upwards [hgv.filter_mono hμ, heS] with x hx h
      rw [Real.inner_apply, ← hx, h.2]
    _ = ∫ x, g x * ∫ w, f (w t) ∂(L x).toMeasure := by rw [Measure.restrict_univ]
    _ = ∫ x, f x * ∫ w, g (w t) ∂(L' x).toMeasure :=
      diss_viscous_duality_compact_pairing hd hg j nu t f g hf hg'
    _ = ∫ x, f x * (∫ w, g (w t) ∂(L' x).toMeasure) ∂volume.restrict univ := by
      rw [Measure.restrict_univ]
    _ = ∫ x, inner ℝ (T t v x) (u x) ∂volume.restrict univ := by
      apply integral_congr_ae
      filter_upwards [hfu.filter_mono hμ, heT] with x hx h
      rw [Real.inner_apply, ← hx, h.2, mul_comm]

/-- At each time the whole-space viscous L² semigroups for opposite signs are adjoints. -/
theorem diss_viscous_whole_space_adjoint (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃ S T : StronglyContinuousContractionSemigroup
        (Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))),
      Interfaces.Invariance.isWholeSpacePathSemigroup (livePathLawFor hd hg j nu) S ∧
      Interfaces.Invariance.isWholeSpacePathSemigroup
        (livePathLawFor hd hg (killedNegateSample j) nu) T ∧
      ∀ (t : ℝ≥0) (u v : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))),
        inner ℝ v (S t u) = inner ℝ (T t v) u := by
  obtain ⟨S, hS, _⟩ := diss_viscous_whole_space_semigroup hd hg j nu
  obtain ⟨T, hT, _⟩ := diss_viscous_whole_space_semigroup hd hg (killedNegateSample j) nu
  refine ⟨S, T, hS, hT, fun t u v => ?_⟩
  let A := {f : DissipationL2 d | ∃ a : Vec d →ᵇ ℝ, HasCompactSupport a ∧
    (a : Vec d → ℝ) =ᵐ[volume] f}
  have hA : Dense A := diss_dense_compact_representatives
  have hfixed (u : DissipationL2 d) (hu : u ∈ A) (v : DissipationL2 d) :
      inner ℝ v (S t u) = inner ℝ (T t v) u := by
    have hclosed : IsClosed {w : DissipationL2 d | inner ℝ w (S t u) = inner ℝ (T t w) u} :=
      isClosed_eq (continuous_id.inner continuous_const) ((T t).continuous.inner continuous_const)
    apply closure_minimal (t := {w : DissipationL2 d | inner ℝ w (S t u) = inner ℝ (T t w) u})
      ?_ hclosed (hA v)
    rintro w ⟨g, hg', hgw⟩
    obtain ⟨f, hf, hfu⟩ := hu
    exact diss_wholeSpace_adjoint_on_compact hd hg j nu hS hT t u w f g hf hg' hfu hgw
  have hclosed : IsClosed {w : DissipationL2 d | inner ℝ v (S t w) = inner ℝ (T t v) w} :=
    isClosed_eq (continuous_const.inner (S t).continuous) (continuous_const.inner continuous_id)
  exact closure_minimal (t := {w : DissipationL2 d | inner ℝ v (S t w) = inner ℝ (T t v) w})
    (fun x hx => hfixed x hx v) hclosed (hA u)

end SpontaneousStochasticity.Invariance
