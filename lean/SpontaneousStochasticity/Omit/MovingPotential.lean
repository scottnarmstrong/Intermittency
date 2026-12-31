module

public import SpontaneousStochasticity.Omit.GradientAveraging
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Omit.BoxShift
import SpontaneousStochasticity.Dirmean.LocalPairing
import Homogenization.Geometry.Translation

/-! # The weak gradient of the physical moving-average potential -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open Interfaces.Common
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- The spatial averaging measure is normalized volume on the centered
open window. At an admissible center its integrals agree with physical
box averages. -/
theorem omission_moving_integral_eq {d : ℕ} (a : ℤ) (x : Vec d) (f : Vec d → ℝ) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ a)
    let η := normalizedVolumeMeasureOn Q
    (∫ y, f (x + y) ∂η) = volumeAverage (openCube x ((3 : ℝ) ^ a)) f := by
  intro Q η
  rw [← omission_translate_openCube_origin x ((3 : ℝ) ^ a)]
  rw [show η = (volume Q)⁻¹ • volume.restrict Q from normalizedVolumeMeasureOn_def Q,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  unfold volumeAverage
  rw [volume_translateSet_eq, ← setIntegral_comp_addRight_translateSet x Q f]
  simp only [Q, add_comm x]

/-- Every realization with the stationary weak gradient has a moving
average on the interior cube, with the box-averaged stationary gradient
on a common probability-one event. -/
theorem ae_omission_moving_potential {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (a b : ℤ) (hab : a ≤ b) (e : Vec d) (F : ShellGradientL2 P) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ a)
    let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    let η := normalizedVolumeMeasureOn Q
    ∀ᵐ ω ∂P.toMeasure, ∀ u : H1Function U, isBlockPotentialOn e F ω u →
      ∃ v : H1Function W,
        v.toFun = (fun x => ∫ y, u.toFun (x + y) ∂η) ∧
        v.grad =ᵐ[volume.restrict W] blockGradientRealization e (omissionBoxAverage hP a F) ω := by
  intro Q W U η
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ a) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hW : volume W = ENNReal.ofReal (((3 : ℝ) ^ b) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  let : IsProbabilityMeasure η := isProbabilityMeasure_normalizedVolumeMeasureOn
    (by rw [hQ]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (hQ.trans_ne ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr (hW.trans_ne ENNReal.ofReal_ne_top)
  have hopen := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ b)).isOpen
  have hqU (x : Vec d) (hx : x ∈ W) : translateSet x Q ⊆ U := by
    intro z hz
    have hz' := mem_translateSet_iff_sub_mem.mp hz
    have hscale : (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) hab
    have hnext : (3 : ℝ) ^ (b + 1) = ((3 : ℝ) ^ b) * 3 := by
      rw [zpow_add₀ (by norm_num), zpow_one]
    have hpos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    intro i hi
    have hzᵢ := hz' i hi
    have hxᵢ := hx i hi
    change 0 - (3 : ℝ) ^ a / 2 < z i - x i ∧ z i - x i < 0 + (3 : ℝ) ^ a / 2 at hzᵢ
    change 0 - (3 : ℝ) ^ b / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ b / 2 at hxᵢ
    change 0 - (3 : ℝ) ^ (b + 1) / 2 < z i ∧ z i < 0 + (3 : ℝ) ^ (b + 1) / 2
    rw [hnext]
    exact ⟨by linarith only [hzᵢ.1, hxᵢ.1, hscale, hpos], by linarith only [hzᵢ.2, hxᵢ.2, hscale, hpos]⟩
  have hm : ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
      MemLp (fun y => shellRealization F ω (x + y)) 2 η := by
    have he := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) η
    let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
    have hT : Measure.QuasiMeasurePreserving T (P.toMeasure.prod volume) P.toMeasure := by
      refine ⟨measurable_shellRealization measurable_id, ?_⟩
      rw [map_shell_shift_prod hP volume]
      exact Measure.smul_absolutelyContinuous
    have H := hT.ae he
    have H' := Measure.ae_ae_of_ae_prod H
    refine H'.mono fun ω hω => hω.mono fun x hx => ?_
    have heq (y : Vec d) : shellRealization F (ShellField.translateSequence x ω) y =
        shellRealization F ω (x + y) := by
      apply congrArg (⇑F)
      funext i
      apply ShellField.ext
      intro t
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc, add_comm x y]
    change MemLp (shellRealization F (ShellField.translateSequence x ω)) 2 η at hx
    rw [show shellRealization F (ShellField.translateSequence x ω) =
      (fun y => shellRealization F ω (x + y)) from funext heq] at hx
    exact hx
  filter_upwards [ae_omission_moving_gradient hP a F, hm] with ω hω hLp
  intro u hu
  obtain ⟨v, hv, hvg⟩ := exists_omission_moving_average_h1 hopen η
    (omission_moving_windows_inside a b hab) u
  refine ⟨v, hv, ?_⟩
  filter_upwards [hω.filter_mono (ae_mono Measure.restrict_le_self),
    hLp.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem hopen.measurableSet] with x hx hxi hxW
  have hDom := Measure.restrict_mono (hqU x hxW) (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have htr := (measurePreserving_addRight_restrict_translateSet x Q).quasiMeasurePreserving.ae
    ((show u.grad =ᵐ[volume.restrict U] blockGradientRealization e F ω from hu).filter_mono (ae_mono hDom))
  have hy : ∀ᵐ y ∂η, u.grad (x + y) = blockGradientRealization e F ω (x + y) := by
    rw [show η = (volume Q)⁻¹ • volume.restrict Q from normalizedVolumeMeasureOn_def Q]
    exact (htr.mono fun y hy => by simpa only [add_comm x] using hy).filter_mono (Measure.ae_smul_measure_le _)
  rw [hvg]
  ext i
  let hT := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  have hi := hT.integrable_comp (hxi.integrable (by norm_num))
  calc
    _ = ∫ y, e i + hT (shellRealization F ω (x + y)) ∂η := by
      apply integral_congr_ae
      filter_upwards [hy] with y hy'
      rw [hy']
      simp only [blockGradientRealization, Pi.add_apply, hT, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, HilbertVec.continuousLinearEquivVec_apply]
    _ = e i + hT (∫ y, shellRealization F ω (x + y) ∂η) := by
      rw [integral_add (integrable_const _) hi, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        hT.integral_comp_comm (hxi.integrable (by norm_num))]
    _ = _ := by
      rw [← hx]
      simp only [blockGradientRealization, Pi.add_apply, hT, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, HilbertVec.continuousLinearEquivVec_apply]

end SpontaneousStochasticity.Omit
