module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.Block.Defect3.OscillationMeasurable
public import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.B12.SpatialMoments

/-!
# Moments for the spatially averaged oscillation

The spatial (L^2) average preserves a uniform moment bound when the
probability moment order is at least two.
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

/-- Minkowski's inequality for the averaged oscillation of a family of scalar
Sobolev functions. The measurable input is its scalar L² class. -/
theorem blk_averagedOscillation_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] (x : Vec d) (m l : ℤ)
    {W : Set (Vec d)} (hW : MeasurableSet W) (hWV : W ⊆ cube x m)
    (hW0 : volume W ≠ 0) (hWfin : volume W ≠ ∞)
    {f : Ω → Vec d → ℝ} {w : Ω → ScalarL2 (cube x m)} (hw : StronglyMeasurable w)
    (hf : ∀ ω, f ω =ᵐ[volume.restrict (cube x m)] w ω)
    {q B : ℝ} (hq : 2 ≤ q)
    (hs : ∀ y ∈ W, eLpNorm (fun ω ↦ chainOsc x m (f ω) l y) (ENNReal.ofReal q) μ
      ≤ ENNReal.ofReal B) :
    Measurable (fun ω ↦ averagedOscillation x m l (f ω) W) ∧
      eLpNorm (fun ω ↦ averagedOscillation x m l (f ω) W) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal B := by
  let ν₀ : Measure W := Measure.comap Subtype.val volume
  let ν := (volume W)⁻¹ • ν₀
  have hν₀ : ν₀ Set.univ = volume W := by
    rw [show ν₀ Set.univ = (Measure.map Subtype.val ν₀) Set.univ from
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ).symm,
      map_comap_subtype_coe hW, Measure.restrict_apply_univ]
  let : IsProbabilityMeasure ν := ⟨by
    simp [ν, hν₀, ENNReal.inv_mul_cancel hW0 hWfin]⟩
  let G (p : Ω × W) := chainOsc x m (f p.1) l p.2
  have hG : StronglyMeasurable G := by
    have hm : Measurable (fun p : Ω × W ↦ (⟨p.2.val, hWV p.2.property⟩ : cube x m)) :=
      (measurable_subtype_coe.comp measurable_snd).subtype_mk
    have H := (blk_stronglyMeasurable_clipped_oscillation x m l hw).comp_measurable
      (hm.prodMk measurable_fst)
    have he (p : Ω × W) := congrFun (congrFun (chain_osc_congr (z := x) (mΞ := m) (hf p.1)) l) p.2
    convert H using 1
    funext p
    exact he p
  let J := fun ω ↦ ∫ y : W, G (ω, y) ^ 2 ∂ν
  have hJ : StronglyMeasurable J := (hG.pow 2).integral_prod_right'
  have hJ0 (ω) : 0 ≤ J ω := integral_nonneg (fun _ ↦ sq_nonneg _)
  have he (ω) : averagedOscillation x m l (f ω) W = Real.sqrt (J ω) := by
    unfold averagedOscillation J ν volumeAverage
    rw [integral_smul_measure, ENNReal.toReal_inv, ← integral_subtype_comap hW]
    rfl
  have hq0 : 0 < q / 2 := by linarith
  have hrw {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ) (hF0 : ∀ ω, 0 ≤ F ω) :
      eLpNorm (fun ω ↦ F ω ^ 2) (ENNReal.ofReal (q / 2)) μ =
        eLpNorm F (ENNReal.ofReal q) μ ^ 2 := by
    have hmul : ENNReal.ofReal (q / 2) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul hq0.le]
      ring_nf
    simpa only [Real.norm_of_nonneg (hF0 _), Real.rpow_two, ENNReal.rpow_two, hmul] using
      eLpNorm_norm_rpow (p := ENNReal.ofReal (q / 2)) F hF (by norm_num : (0 : ℝ) < 2)
  have hG2 (y : W) : AEStronglyMeasurable (fun ω ↦ G (ω, y) ^ 2) μ :=
    ((hG.comp_measurable (measurable_prodMk_right (y := y))).pow 2).aestronglyMeasurable
  have hJ' : eLpNorm J (ENNReal.ofReal (q / 2)) μ ≤ ENNReal.ofReal B ^ 2 := by
    simp only [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.2 hq0)
      ENNReal.ofReal_ne_top hJ.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    refine eLpNorm'_spatialAverage_le (ν := ν) (hG.pow 2) (by linarith) ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      change eLpNorm' (fun ω ↦ G (ω, y) ^ 2) (q / 2) μ ≤ _
      rw [← ENNReal.toReal_ofReal hq0.le, ← eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_ne_zero_iff.2 hq0) ENNReal.ofReal_ne_top (hG2 y)]
      rw [hrw (F := fun ω ↦ G (ω, y)) (hG.comp_measurable (measurable_prodMk_right (y := y))).aestronglyMeasurable
        (fun ω ↦ chainOsc_nonneg x m (f ω) l y)]
      exact pow_le_pow_left' (hs y y.property) 2
  simp_rw [he]
  refine ⟨hJ.measurable.sqrt, ?_⟩
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  simp only [ENNReal.rpow_two]
  rw [← hrw (F := fun ω ↦ Real.sqrt (J ω)) hJ.measurable.sqrt.aestronglyMeasurable
    (fun _ ↦ Real.sqrt_nonneg _)]
  simpa only [Real.sq_sqrt (hJ0 _)] using hJ'

end AnomalousScaling.Block
