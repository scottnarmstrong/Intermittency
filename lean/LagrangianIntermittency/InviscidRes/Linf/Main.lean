module

public import LagrangianIntermittency.InviscidRes.Linf.Laplace
public import SpontaneousStochasticity.Frozen.Defs.HasPathGeneratorValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The `L^∞` bound for the resolvent of a path semigroup, and the resolvent shift

SS10:514 asserts that `(λ − L)^{-1} f` lies in `L² ∩ L^∞` for `f ∈ L² ∩ L^∞`, without proof.

* `lrlinf_orbit_bound`: `|S t f| ≤ ‖f‖_∞` a.e., from the path representation `IsL2PathOrbit` of `f`,
  provided the path laws do not charge Lebesgue-null sets (`hnull`: the canonical representative
  `⇑f` of an `Lp` class is arbitrary on a null set, so without `hnull` the claim is not a
  consequence of `IsL2PathOrbit`).
* `lrlinf_resolvent`: `‖S.resolvent λ f‖_∞ ≤ λ⁻¹ ‖f‖_∞` (Laplace transform of the orbit,
  `lrlinf_laplace_bound`).
* `lrlinf_shift`: the resolvent identity of SS10:514 on the generator equation. -/

public section

open MeasureTheory MarkovProcess.Semigroup Homogenization MarkovProcess SpontaneousStochasticity
  Set Filter
open scoped NNReal ENNReal

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- If the path laws charge no Lebesgue-null set at any fixed time (for a.e. start in `G`), the
orbit of `f ∈ L^∞` under a path semigroup is bounded by `‖f‖_∞`: `|S t f| ≤ ‖f‖_∞` a.e. -/
theorem lrlinf_orbit_bound {L : Vec d → PathLaw d} (G : TopologicalSpace.Opens (Vec d))
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (G : Set (Vec d)))))
    (hS : ∀ f, IsL2PathOrbit L G f (fun t ↦ S t f))
    (hnull : ∀ (t : ℝ≥0) (N : Set (Vec d)), MeasurableSet N → volume N = 0 →
      ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (L x).toMeasure {w | w t ∈ N} = 0)
    (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (hf : MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))) (t : ℝ≥0) :
    ∀ᵐ x ∂volume.restrict (G : Set (Vec d)),
      |S t f x| ≤ (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal := by
  set c := (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal with hc
  have hb : ∀ᵐ y ∂volume.restrict (G : Set (Vec d)), |f y| ≤ c := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := volume.restrict (G : Set (Vec d)))]
      with y hy
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hy
    have := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hy
    rwa [toReal_enorm, Real.norm_eq_abs] at this
  set N : Set (Vec d) := {y | c < |f y|} ∩ (G : Set (Vec d)) with hN
  have hm : MeasurableSet {y | c < |f y|} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.abs
  have hNm : MeasurableSet N := hm.inter G.isOpen.measurableSet
  have hN0 : volume N = 0 := by
    have := ae_iff.1 hb
    simp only [not_le] at this
    rwa [Measure.restrict_apply hm] at this
  filter_upwards [hS f t, hnull t N hNm hN0] with x ⟨hint, heq⟩ hx
  rw [show (S t f) x = _ from heq]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := c) ?_).trans ?_
  · refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with w hw
    by_cases hG : w t ∈ (G : Set (Vec d))
    · rw [Set.indicator_of_mem hG, Real.norm_eq_abs]
      exact not_lt.1 fun h ↦ hw ⟨h, hG⟩
    · rw [Set.indicator_of_notMem hG, norm_zero]
      exact ENNReal.toReal_nonneg
  · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by simpa [Measure.real] using
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)

/-- `(λ − L_G)^{-1} f` lies in `L^∞` with `‖(λ − L_G)^{-1} f‖_∞ ≤ λ⁻¹ ‖f‖_∞` for `f ∈ L²(G) ∩ L^∞`
(SS10:514), for a semigroup `S` with the path representation `hS` whose path laws charge no
Lebesgue-null set at a fixed time (`hnull`, a hypothesis which is not in the source). -/
theorem lrlinf_resolvent {L : Vec d → PathLaw d} (G : TopologicalSpace.Opens (Vec d))
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (G : Set (Vec d)))))
    (hS : ∀ f, IsL2PathOrbit L G f (fun t ↦ S t f))
    (hnull : ∀ (t : ℝ≥0) (N : Set (Vec d)), MeasurableSet N → volume N = 0 →
      ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (L x).toMeasure {w | w t ∈ N} = 0)
    (lam : PositiveShift) (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (hf : MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))) :
    MemLp (⇑(S.resolvent lam f)) ⊤ (volume.restrict (G : Set (Vec d))) ∧
      (eLpNorm (⇑(S.resolvent lam f)) ⊤ (volume.restrict (G : Set (Vec d)))).toReal ≤
        (lam : ℝ)⁻¹ * (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal := by
  have hb := lrlinf_laplace_bound S lam f (lrlinf_orbit_bound G S hS hnull f hf)
  have hb' : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)),
      ‖S.resolvent lam f x‖ ≤ (lam : ℝ)⁻¹ * (eLpNorm (⇑f) ⊤
        (volume.restrict (G : Set (Vec d)))).toReal := by
    filter_upwards [hb] with x hx using by rwa [Real.norm_eq_abs]
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) _ hb', ?_⟩
  have h := eLpNormEssSup_le_of_ae_bound hb'
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 lam.2.le) ENNReal.toReal_nonneg))

/-- The resolvent identity of SS10:514 on the generator equation: if `L_G u = λu − f` then
`L_G u = 1 • u − (f + (1 − λ) u)`. -/
theorem lrlinf_shift {L : Vec d → PathLaw d} {G : TopologicalSpace.Opens (Vec d)} {lam : ℝ}
    {f u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))}
    (hu : HasPathGeneratorValue L G u (lam • u - f)) :
    HasPathGeneratorValue L G u ((1 : ℝ) • u - (f + (1 - lam) • u)) := by
  rwa [show (1 : ℝ) • u - (f + (1 - lam) • u) = lam • u - f by module]

end

end LagrangianIntermittency.InviscidRes
