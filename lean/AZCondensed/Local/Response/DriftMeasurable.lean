module

public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.sizeDelta
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Local.Response.HarmonicMeasurable
import AZCondensed.Local.Response.HolderMeasurable
import AZCondensed.Local.Response.ForcingSize
import AZCondensed.Model.Solution.InteriorRepresentative
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the two-level response size and its restriction forcing. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Provider
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem coeff_difference_contDiff (M : ABKModel d) {m L : ℤ} (hLm : L ≤ m)
    (ω : ℤ → ShellField d) (i j : Fin d) :
    ContDiff ℝ 1 (fun x ↦ (coeffField M.nu m ω x - coeffField M.nu L ω x) i j) := by
  classical
  by_cases hω : Cutoff.LowerTailGood ω
  · simpa only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, add_sub_add_left_eq_sub]
      using contDiff_one_cutoff_sub_entry ⟨ω, hω⟩ hLm i j
  · simpa only [coeffField, dite_eq_right hω, sub_self, Matrix.zero_apply]
      using (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ 1 (fun _ : Vec d ↦ (0 : ℝ)))

private theorem measurable_skewFieldDiv_sample (M : ABKModel d) {m L : ℤ} (hLm : L ≤ m) (x : Vec d) :
    Measurable (fun ω : ℤ → ShellField d ↦ skewFieldDiv
      (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x) := by
  refine Measurable.of_eval fun j ↦ ?_
  simp only [skewFieldDiv_apply]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  let f (ω : ℤ → ShellField d) (x : Vec d) := (coeffField M.nu m ω x - coeffField M.nu L ω x) i j
  have hf (y : Vec d) : Measurable (fun ω ↦ f ω y) :=
    ((measurable_apply_entry y i j).comp (measurable_coeffField_sample M.nu m)).sub
      ((measurable_apply_entry y i j).comp (measurable_coeffField_sample M.nu L))
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ ↦ fun ω ↦ (n : ℝ) • (f ω (x + (n : ℝ)⁻¹ • basisVec i) - f ω x))
    (fun n ↦ ((hf (x + (n : ℝ)⁻¹ • basisVec i)).sub (hf x)).const_smul (n : ℝ)) ?_
  exact tendsto_pi_nhds.2 fun ω ↦
    (((coeff_difference_contDiff M hLm ω i j).differentiable (by simp) x).hasFDerivAt.lim_real
      (basisVec i)).comp tendsto_natCast_atTop_atTop

private theorem measurable_cube_harmonicExtension (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ξ : (ℤ → ShellField d) → Vec d) (hξ : Measurable ξ)
    [DecidablePred (· ∈ cube z m)] :
    Measurable (fun p : (ℤ → ShellField d) × Vec d ↦
      if p.2 ∈ cube z m then shrinkingAverageLimit (harmonicCubeFun M z m p.1 (ξ p.1)) p.2 else 0) := by
  refine measurable_of_restrict_of_restrict_compl
    ((Model.cube_isDomain z m).1.measurableSet.preimage measurable_snd) ?_ ?_
  · convert (harmCube_measurable_shrinkingAverageLimit M z m ξ hξ).comp
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)) using 1
    · funext p
      exact ite_eq_left (show p.val.2 ∈ cube z m from p.property)
    · exact fun p ↦ p.property
  · convert (measurable_const (a := (0 : ℝ))) using 1
    funext p
    exact ite_eq_right (show p.val.2 ∉ cube z m from p.property)

private theorem measurable_volumeAverage_sections {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω × Vec d → ℝ) (hf : Measurable f) (V : Set (Vec d)) :
    Measurable (fun ω ↦ volumeAverage V (fun y ↦ f (ω, y))) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict V)).measurable.const_mul _

/-- The two-level size is measurable for an almost surely measurable coarse slope. -/
theorem two_level_size_aemeasurable (M : ABKModel d) (m L : ℤ) (z : Vec d)
    (hLm : L ≤ m) (hV : cube z L ⊆ cube (0 : Vec d) m) (ξ : Vec d)
    (hs : AEMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ) M.P.toMeasure) :
    AEMeasurable (fun ω ↦
      let u := harmonicCubeFun M 0 m ω ξ
      ENNReal.ofReal (oscillationScaled L (cube z L) (twoLevelDifference M m L z ω ξ)) +
        sizeDelta M L (cube z L) (fun x ↦ (u x - volumeAverage (cube z L) u) •
          skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x)) M.P.toMeasure := by
  classical
  let Ω := ℤ → ShellField d
  let W := cube (0 : Vec d) m
  let V := cube z L
  let s (ω : Ω) := matVecMul (freshPairMatrix M 0 z m L ω) ξ
  let s' := hs.mk s
  let u' (p : Ω × Vec d) := if p.2 ∈ W then
    shrinkingAverageLimit (harmonicCubeFun M 0 m p.1 ξ) p.2 else 0
  let v' (p : Ω × Vec d) := if p.2 ∈ V then
    shrinkingAverageLimit (harmonicCubeFun M z L p.1 (s' p.1)) p.2 else 0
  let w' (p : Ω × Vec d) := u' p - v' p
  have hum : Measurable u' := measurable_cube_harmonicExtension M 0 m _ measurable_const
  have hvm : Measurable v' := measurable_cube_harmonicExtension M z L _ hs.measurable_mk
  have hwm : Measurable w' := hum.sub hvm
  let b (ω : Ω) (x : Vec d) := skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x
  let g' (ω : Ω) (x : Vec d) := (u' (ω, x) - volumeAverage V (fun y ↦ u' (ω, y))) • b ω x
  have hVopen := (Model.cube_isDomain z L).1
  have humean := measurable_volumeAverage_sections u' hum V
  have hgc (ω : Ω) : ContinuousOn (g' ω) V := by
    have hb : Continuous (b ω) := continuous_pi fun i ↦
      continuous_skewFieldDiv_apply (coeff_difference_contDiff M hLm ω) i
    have hu : ContinuousOn (fun x ↦ u' (ω, x)) V :=
      ((harmonicCubeFun_continuousRepresentative M 0 m ω ξ).1.mono hV).congr fun x hx ↦
        show (if x ∈ W then _ else 0) = _ from ite_eq_left (show x ∈ W from hV hx)
    exact (hu.sub continuousOn_const).smul hb.continuousOn
  have hgm (x : Vec d) : Measurable (fun ω ↦ g' ω x) :=
    ((hum.comp measurable_prodMk_right).sub humean).smul (measurable_skewFieldDiv_sample M hLm x)
  have hsize : Measurable (fun ω ↦ sizeDelta M L V (g' ω)) :=
    (measurable_holderHalfSeminorm_continuous hVopen (Model.cube_isDomain z L).2.2 g'
      hgc (fun x _ ↦ hgm x)).const_mul _
  have hwmean := measurable_volumeAverage_sections w' hwm V
  have hosc : Measurable (fun ω ↦ oscillationScaled L V (fun y ↦ w' (ω, y))) := by
    unfold oscillationScaled normalizedL2On
    exact (Real.continuous_sqrt.measurable.comp (measurable_volumeAverage_sections
      (fun p : Ω × Vec d ↦ (w' p - volumeAverage V (fun y ↦ w' (p.1, y))) ^ 2)
      ((hwm.sub (hwmean.comp measurable_fst)).pow_const _) V)).const_mul _
  refine (hosc.ennreal_ofReal.add hsize).aemeasurable.congr ?_
  filter_upwards [hs.ae_eq_mk] with ω hsω
  change s ω = s' ω at hsω
  let u := harmonicCubeFun M 0 m ω ξ
  let v := harmonicCubeFun M z L ω (s ω)
  have hua : (fun x ↦ u' (ω, x)) =ᵐ[volume.restrict V] u := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet, ae_restrict_of_ae_restrict_of_subset hV
      (harmonicCubeFun_continuousRepresentative M 0 m ω ξ).2] with x hx hux
    simpa only [u', ite_eq_left (show x ∈ W from hV hx)] using hux
  have hva : (fun x ↦ v' (ω, x)) =ᵐ[volume.restrict V] v := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet,
      (harmonicCubeFun_continuousRepresentative M z L ω (s ω)).2] with x hx hvx
    simpa only [v', ite_eq_left hx, ← hsω] using hvx
  have hwa : (fun x ↦ w' (ω, x)) =ᵐ[volume.restrict V] twoLevelDifference M m L z ω ξ := by
    filter_upwards [hua, hva] with x hux hvx
    exact congrArg₂ (· - ·) hux hvx
  have hga : g' ω =ᵐ[volume.restrict V] (fun x ↦ (u x - volumeAverage V u) • b ω x) := by
    have hmean : volumeAverage V (fun y ↦ u' (ω, y)) = volumeAverage V u := by
      rw [volumeAverage, volumeAverage, integral_congr_ae hua]
    filter_upwards [hua] with x hx
    change (u' (ω, x) - _) • b ω x = _
    rw [hx, hmean]
  have hoa : oscillationScaled L V (fun y ↦ w' (ω, y)) =
      oscillationScaled L V (twoLevelDifference M m L z ω ξ) := by
    have hmean : volumeAverage V (fun y ↦ w' (ω, y)) =
        volumeAverage V (twoLevelDifference M m L z ω ξ) := by
      rw [volumeAverage, volumeAverage, integral_congr_ae hwa]
    unfold oscillationScaled
    rw [hmean]
    congr 1
    exact Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      (hwa.mono fun _ hx ↦ congrArg (· - volumeAverage V (twoLevelDifference M m L z ω ξ)) hx)
  exact congrArg₂ (· + ·) (congrArg ENNReal.ofReal hoa) (sizeDelta_congr_ae M L hga)

end AZCondensed.Local.Response
