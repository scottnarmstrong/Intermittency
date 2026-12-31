module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Segment integrals of continuous versions

Integration in a spatial parameter commutes almost surely with taking jointly measurable
representatives of integrable curves in the space of square-integrable random variables.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace MatrixChaos.Fields.Smooth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_norm_coe_l2_le (f : Lp ℝ 2 P) :
    (∫ ω, ‖f ω‖ ∂P) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- The integral of an (L^2)-valued curve agrees with integration of its jointly measurable
representatives, almost surely. -/
theorem ae_integral_l2_apply {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν]
    {f : ι → Lp ℝ 2 P} (hf : Integrable f ν) {g : ι → Ω → ℝ}
    (hg : Measurable (Function.uncurry g)) (hgf : ∀ t, g t =ᵐ[P] f t) :
    ⇑(∫ t, f t ∂ν) =ᵐ[P] fun ω => ∫ t, g t ω ∂ν := by
  have hnorm (t : ι) : (∫ ω, ‖g t ω‖ ∂P) ≤ ‖f t‖ :=
    (integral_congr_ae ((hgf t).mono fun _ h => congrArg norm h)).le.trans
      (integral_norm_coe_l2_le _)
  have hprod : Integrable (Function.uncurry g) (ν.prod P) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun t =>
        ((Lp.memLp (f t)).integrable one_le_two).congr (hgf t).symm
    · refine hf.norm.mono' hg.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
      exact ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hnorm t
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable one_le_two) hprod.integral_prod_right ?_
  intro s hs hsf
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hs hsf.ne 1)
  have hL (u : Lp ℝ 2 P) : L u = ∫ ω in s, u ω ∂P :=
    L2.inner_indicatorConstLp_one hs hsf.ne u
  have hp : Integrable (Function.uncurry g) (ν.prod (P.restrict s)) :=
    hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← hL, ← L.integral_comp_comm hf, ← integral_integral_swap hp]
  exact integral_congr_ae <| ae_of_all _ fun t => by
    dsimp only
    rw [hL]
    exact integral_congr_ae (ae_restrict_of_ae (hgf t).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous candidate derivative that integrates to the increments along segments is the
Fréchet derivative. -/
theorem hasFDerivAt_of_segment_integral {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hD : Continuous D)
    (hseg : ∀ x v, f (x + v) - f x = ∫ t in (0 : ℝ)..1, D (x + t • v) v) (x : E) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (hD.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  have hv' : ‖v‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hc : Continuous (fun t : ℝ => D (x + t • v) v) :=
    (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hsub :
      f (x + v) - f x - D x v = ∫ t in (0 : ℝ)..1, (D (x + t • v) - D x) v := by
    rw [hseg]
    have hconst : (∫ _t in (0 : ℝ)..1, D x v) = D x v := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← hconst, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [sub_apply]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖) ?_).trans_eq ?_
  · intro t ht
    have ht' := (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht : t ∈ Ioc (0 : ℝ) 1)
    have hdist : dist (x + t • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht'.2).trans_lt hv'
    exact ((D (x + t • v) - D x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using (hclose hdist).le)
        (norm_nonneg v))
  · simp only [sub_zero, abs_one, mul_one]

end MatrixChaos.Fields.Smooth
