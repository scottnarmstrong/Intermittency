module

public import AnomalousScaling.Prelim.Shell.Solution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Measurability of continuous representatives of Dirichlet gradients

Recover each point value as the limit of shrinking averages. Their dependence
on the forcing is through deterministic `L²` inner products.
-/

public section

open Homogenization MeasureTheory Filter DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace Topology

namespace AnomalousScaling.Prelim.Shell

private theorem tendsto_mean_smallBall {d : ℕ} {U : Set (Vec d)}
    {x : Vec d} (hx : x ∈ U) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {g : Vec d → ℝ} (hg : ContinuousOn g U) (hgi : IntegrableOn g U) :
    let S (n : ℕ) := U ∩ Metric.ball x (1 / ((n : ℝ) + 1))
    Tendsto (fun n ↦ (volume (S n)).toReal⁻¹ * ∫ y in S n, g y) atTop (𝓝 (g x)) := by
  intro S
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.1 (hg x hx) (ε / 2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have hSn : IsOpen (S n) := hU.inter Metric.isOpen_ball
  have hSx : x ∈ S n := ⟨hx, Metric.mem_ball_self (by positivity)⟩
  have hm : volume (S n) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hUb.measure_lt_top
  have hp : 0 < (volume (S n)).toReal :=
    ENNReal.toReal_pos (hSn.measure_pos volume ⟨x, hSx⟩).ne' hm.ne
  have he : (volume (S n)).toReal⁻¹ * (∫ y in S n, g y) - g x =
      (volume (S n)).toReal⁻¹ * ∫ y in S n, (g y - g x) := by
    let _ : IsFiniteMeasure (volume.restrict (S n)) := ⟨by simpa using hm⟩
    rw [integral_sub (hgi.mono_set Set.inter_subset_left) (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc]
    have hone : (volume (S n)).toReal⁻¹ * volume.real (U ∩ Metric.ball x (1 / ((n : ℝ) + 1))) = 1 :=
      inv_mul_cancel₀ hp.ne'
    rw [hone, one_mul]
  rw [Real.dist_eq, ← Real.norm_eq_abs, he, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
  calc
    _ ≤ (volume (S n)).toReal⁻¹ * ((ε / 2) * (volume (S n)).toReal) := by
      refine mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hm ?_) (inv_nonneg.2 hp.le)
      intro y hy
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hdist hy.1 ((Metric.mem_ball.1 hy.2).trans hn)).le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- If the forcing is jointly measurable, the continuous representatives of
the corresponding AZ solution gradients are measurable at every interior point. -/
theorem measurable_solutionGrad_id_continuous_eval {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (aId : IsUniformlyElliptic U (fun _ ↦ 1))
    (F : Ω → Vec d → HilbertVec d) (hF : Measurable (Function.uncurry F))
    (f : Ω → HilbertVectorL2 U) (hf : ∀ ω, f ω =ᵐ[volume.restrict U] F ω)
    (G : Ω → Vec d → Vec d) (hG : ∀ ω, ContinuousOn (G ω) U)
    (hGe : ∀ ω, G ω =ᵐ[volume.restrict U]
      solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (f ω)))
    (x : Vec d) (hx : x ∈ U) :
    Measurable (fun ω ↦ G ω x) := by
  obtain ⟨T, _, hT⟩ := exists_solutionZeroTrace_id_gradientCLM hU aId
  have hg (ω : Ω) : T (f ω) =ᵐ[volume.restrict U] fun y ↦ HilbertVec.ofVec (G ω y) := by
    filter_upwards [hGe ω, coeFn_hilbertVectorL2ToVectorL2 (T (f ω))] with y hy hTy
    have hy' : (T (f ω) y).toVec = G ω y := by
      rw [hTy.symm, hy, solutionGrad, zero_add, hT]
    rw [← hy', HilbertVec.ofVec_toVec]
  refine Measurable.of_eval fun i ↦ ?_
  let S (n : ℕ) := U ∩ Metric.ball x (1 / ((n : ℝ) + 1))
  let m (n : ℕ) (ω : Ω) := (volume (S n)).toReal⁻¹ * ∫ y in S n, G ω y i
  have hs (n : ℕ) : MeasurableSet (S n) := hU.1.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hcoord (v : HilbertVec d) : ⟪HilbertVec.ofVec (basisVec i), v⟫ = v.toVec i := by
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    simp [vecDot, basisVec_apply]
  have hi (ω : Ω) : IntegrableOn (fun y ↦ G ω y i) U := by
    have hh' : Integrable (fun y ↦ ⟪HilbertVec.ofVec (basisVec i), T (f ω) y⟫) (volume.restrict U) := by
      let _ : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
      have hl := (innerSL ℝ (HilbertVec.ofVec (basisVec i))).comp_memLp' (Lp.memLp (T (f ω)))
      exact hl.integrable one_le_two
    apply hh'.congr
    filter_upwards [hg ω] with y hy
    rw [hy, hcoord, HilbertVec.toVec_ofVec]
  have hm (n : ℕ) : Measurable (m n) := by
    let K : HilbertVectorL2 U := indicatorConstLp 2 (hs n)
      (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hU.2.1.measure_lt_top))
      (HilbertVec.ofVec (basisVec i))
    let P := T.adjoint K
    have hk (ω : Ω) : ⟪K, T (f ω)⟫ = ∫ y in S n, G ω y i := by
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ, Measure.restrict_restrict (hs n),
        Set.inter_eq_left.2 Set.inter_subset_left]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hg ω)]
        with y hy
      rw [hy, hcoord, HilbertVec.toVec_ofVec]
    have hPm := Lp.aestronglyMeasurable P
    let Q := hPm.mk P
    have hp (ω : Ω) : ⟪P, f ω⟫ = ∫ y in U, ⟪Q y, F ω y⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hPm.ae_eq_mk, hf ω] with y hy hfy
      rw [hy, hfy]
    have hM : Measurable (fun p : Ω × Vec d ↦ ⟪Q p.2, F p.1 p.2⟫) :=
      continuous_inner.measurable.comp ((hPm.stronglyMeasurable_mk.measurable.comp measurable_snd).prodMk hF)
    have hme := hM.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)
    have he (ω : Ω) : m n ω = (volume (S n)).toReal⁻¹ * ∫ y in U, ⟪Q y, F ω y⟫ := by
      change _ * (∫ y in S n, G ω y i) = _
      rw [← hp, ContinuousLinearMap.adjoint_inner_left, hk]
    rw [funext he]
    exact hme.measurable.const_mul _
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact tendsto_mean_smallBall hx hU.1 hU.2.1 ((continuous_apply i).comp_continuousOn (hG ω)) (hi ω)

end AnomalousScaling.Prelim.Shell
