module

public import IntermittentField.Inviscid.Derivative.L1
import Mathlib.Topology.MetricSpace.Perfect

/-! # The supremum over `g` as a countable family (07:75)

The unit ball of `L^∞(D)` is separable in `L²(D)`, so it has a countable `L²`-dense subfamily `ivderiv_family`;
suprema over `g` of functionals that are continuous in the `L²(D)`-norm may be taken over it. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The unit ball of `L^∞(D)` among functions. -/
abbrev IvderivBall (d : ℕ) [NeZero d] (g : Vec d → ℝ) : Prop :=
  MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ∧
    lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1

/-- Existence of a countable `L²(D)`-dense family in the unit ball of `L^∞(D)`. -/
theorem ivderiv_family_exists (d : ℕ) [NeZero d] :
    ∃ 𝒢 : Set (Vec d → ℝ), 𝒢.Countable ∧ (∀ g ∈ 𝒢, IvderivBall d g) ∧
      ∀ g, IvderivBall d g → ∀ ε : ℝ, 0 < ε → ∃ g' ∈ 𝒢,
        eLpNorm (fun x ↦ g x - g' x) 2 (volume.restrict (cube (0 : Vec d) 0)) < ENNReal.ofReal ε := by
  let μ := volume.restrict (cube (0 : Vec d) 0)
  let S : Set (Lp ℝ 2 μ) := {f | ∀ᵐ x ∂μ, |f x| ≤ 1}
  obtain ⟨t, htS, htc, hSt⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  refine ⟨(fun f : Lp ℝ 2 μ ↦ (f : Vec d → ℝ)) '' t, htc.image _, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ivderiv_unitBall (Lp.aestronglyMeasurable f) (htS hf)
  · rintro g ⟨hg, hgn⟩ ε hε
    have hgb : ∀ᵐ x ∂μ, |g x| ≤ 1 := by
      filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
      simpa using hx.trans hgn
    have hg2 : MemLp g 2 μ := hg.mono_exponent le_top
    have hfg : hg2.toLp g ∈ S := by
      filter_upwards [hg2.coeFn_toLp, hgb] with x h1 h2
      rwa [h1]
    obtain ⟨f', hf't, hd⟩ := Metric.mem_closure_iff.1 (hSt hfg) ε hε
    refine ⟨_, ⟨f', hf't, rfl⟩, ?_⟩
    have h1 : eLpNorm (fun x ↦ g x - f' x) 2 μ = ‖hg2.toLp g - f'‖ₑ := by
      rw [Lp.enorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp, Lp.coeFn_sub (hg2.toLp g) f'] with x h2 h3
      rw [h3, Pi.sub_apply, h2]
    rw [h1, ← edist_eq_enorm_sub, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hd
/-- The countable family of test functions `g` of 07:75: a countable subset of the unit ball of `L^∞(D)`
that is dense in it for the norm of `L²(D)`. -/
@[expose] noncomputable def ivderiv_family (d : ℕ) [NeZero d] : Set (Vec d → ℝ) :=
  Classical.choose (ivderiv_family_exists d)

/-- `ivderiv_family` is countable. -/
theorem ivderiv_family_countable : (ivderiv_family d).Countable :=
  (Classical.choose_spec (ivderiv_family_exists d)).1

/-- The members of `ivderiv_family` lie in the unit ball of `L^∞(D)`. -/
theorem ivderiv_family_ball {g : Vec d → ℝ} (hg : g ∈ ivderiv_family d) : IvderivBall d g :=
  (Classical.choose_spec (ivderiv_family_exists d)).2.1 g hg

/-- `ivderiv_family` is dense in the unit ball of `L^∞(D)` for the `L²(D)`-norm. -/
theorem ivderiv_family_dense {g : Vec d → ℝ} (hg : IvderivBall d g) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' ∈ ivderiv_family d,
      eLpNorm (fun x ↦ g x - g' x) 2 (volume.restrict (cube (0 : Vec d) 0)) < ENNReal.ofReal ε :=
  (Classical.choose_spec (ivderiv_family_exists d)).2.2 g hg ε hε

end IntermittentField
