module

public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Measurable continuous representatives for increments

For a fixed domain, each ball average is a scalar product in (L^2).
A countable sequence of radii gives point evaluation. Interior continuity
then gives joint measurability in the environment and position.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal RealInnerProductSpace Topology

namespace AnomalousScaling

variable {d : ℕ} [NeZero d] {U : Set (Vec d)} {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero d] in
private theorem measurable_increment_continuous_eval (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {F : Ω → ScalarL2 U} (hF : StronglyMeasurable F)
    {v : Ω → Vec d → ℝ} (hvc : ∀ ω, ContinuousOn (v ω) U)
    (hvi : ∀ ω, IntegrableOn (v ω) U)
    (hva : ∀ ω, v ω =ᵐ[volume.restrict U] F ω) (x : U) :
    Measurable fun ω ↦ v ω x := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let A (k : ℕ) (ω : Ω) := ⨍ y in U ∩ Metric.ball x.1 (ε k), v ω y
  have hε : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ show 0 < ε k by dsimp [ε]; positivity⟩
  refine measurable_of_tendsto_metrizable (f := A) (fun k ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  · let B := Metric.ball x.1 (ε k)
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hfinite : (volume.restrict U) B ≠ ⊤ :=
      ((measure_mono (Set.subset_univ B)).trans_lt (by
        rw [Measure.restrict_apply_univ]
        exact hUb.measure_lt_top)).ne
    let P : ScalarL2 U := indicatorConstLp 2 hB hfinite (1 : ℝ)
    have hA (ω : Ω) : A k ω = (volume.real (U ∩ B))⁻¹ * ⟪P, F ω⟫ := by
      rw [L2.inner_indicatorConstLp_one, Measure.restrict_restrict hB, Set.inter_comm B U]
      simp only [A, setAverage_eq, smul_eq_mul]
      exact congrArg ((volume.real (U ∩ B))⁻¹ * ·) (integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hva ω)))
    change Measurable (A k)
    rw [funext hA]
    exact ((continuous_const.inner continuous_id).comp_stronglyMeasurable hF).measurable.const_mul _
  · have hlim := tendsto_increment_ballAverage hU (hvc ω) (hvi ω) (EventuallyEq.refl _ _) x.2
    refine (hlim.comp hε).congr' ?_
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU x.1 x.2
    filter_upwards [hε.eventually (Ioo_mem_nhdsGT hδ)] with k hk
    have hk' : ε k < δ := hk.2
    have heq : U ∩ Metric.ball x.1 (ε k) = Metric.ball x.1 (ε k) :=
      Set.inter_eq_right.2 ((Metric.ball_subset_ball hk'.le).trans hsub)
    dsimp only [A, Function.comp_apply]
    rw [heq]

/-- Jointly measurable continuous representatives of a family of homogeneous cutoff solutions,
when the cutoff coefficient entries are measurable in the parameter. -/
theorem exists_measurable_cutoffSolution (hd : 2 ≤ d) (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (W : Ω → ℤ → ShellField d)
    (hW : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ coeffField ν l (W ω) x i j)
    (ξ : Vec d) :
    ∃ v : Ω → Vec d → ℝ, Measurable (Function.uncurry v) ∧
      ∀ ω, ContinuousOn (v ω) U ∧ IntegrableOn (v ω) U ∧ v ω =ᵐ[volume.restrict U]
        TwoLevel.solutionFun U hU (coeffField ν l (W ω))
          (coeffField_isUniformlyElliptic hν l (W ω) hU.2.1) ξ 0 := by
  classical
  let a (ω : Ω) := coeffField ν l (W ω)
  let ha (ω : Ω) := coeffField_isUniformlyElliptic hν l (W ω) hU.2.1
  let w (ω : Ω) := solutionZeroTrace U hU (a ω) (ha ω) ξ 0
  let : IsFiniteMeasure (volumeMeasureOn U) := hUc.isBoundedDomain.isFiniteMeasure_restrict_volume
  let f := H1Function.affineOnIsSobolevRegularDomain hUc.isSobolevRegularDomain ξ
  let F (ω : Ω) : ScalarL2 U := f.toScalarL2 + ZeroTraceSobolev.toL2 (w ω)
  have hw : StronglyMeasurable w := stronglyMeasurable_solutionZeroTrace hν hU
    (fun ω i j ↦ (continuous_coeffField ν l (W ω)).matrix_elem i j)
    (fun ω ↦ coeffField_add_swap ν l (W ω)) hW ha ξ 0
  have hF : StronglyMeasurable F :=
    stronglyMeasurable_const.add (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)
  choose v hvc hvi hva using fun ω ↦ exists_cutoffSolution_continuousOn hd hUc hU hν l (W ω) ξ
  have hvF (ω : Ω) : v ω =ᵐ[volume.restrict U] F ω := by
    refine (hva ω).trans ?_
    filter_upwards [Lp.coeFn_add f.toScalarL2 (ZeroTraceSobolev.toL2 (w ω)),
      f.coeFn_toScalarL2] with x hx hfx
    rw [show F ω x = _ from hx, Pi.add_apply, hfx]
    exact congrArg (· + ZeroTraceSobolev.toL2 (w ω) x)
      (H1Function.affineOnIsSobolevRegularDomain_apply hUc.isSobolevRegularDomain ξ x).symm
  have hm : Measurable (fun q : U × Ω ↦ v q.2 q.1.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ continuousOn_iff_continuous_domRestrict.1 (hvc ω))
      (measurable_increment_continuous_eval hU.1 hU.2.1 hF hvc hvi hvF)
  obtain ⟨V, hVm, hV⟩ := ((MeasurableEmbedding.subtype_coe hU.1.measurableSet).prodMap
    (MeasurableEmbedding.id (α := Ω))).exists_measurable_extend hm (fun _ ↦ inferInstance)
  refine ⟨fun ω x ↦ V (x, ω), hVm.comp measurable_swap, fun ω ↦ ?_⟩
  have hEq : Set.EqOn (fun x ↦ V (x, ω)) (v ω) U := fun x hx ↦ congrFun hV (⟨x, hx⟩, ω)
  have hAE : (fun x ↦ V (x, ω)) =ᵐ[volume.restrict U] v ω :=
    ae_restrict_of_forall_mem (μ := volume) hU.1.measurableSet hEq
  exact ⟨(hvc ω).congr hEq, (hvi ω).congr hAE.symm, hAE.trans (hva ω)⟩

end AnomalousScaling
