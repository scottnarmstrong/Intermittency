module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Slopes.Conditional2.Spatial
public import AZCondensed.Slopes.Matrix.AffineWeight
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Spatial readout of the continuous single-shell tensor -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

private theorem measurable_shellEntryAt_readout {z : Vec d} {m : ℤ}
    (i l : Fin d)
    (hc : ∀ j : ShellField d, Continuous (fun x : cube z m ↦ oneShellTensorAt z m j x i l))
    (hm : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x i l)) :
    Measurable (fun a : cube z m × ShellField d ↦ oneShellTensorAt z m a.2 a.1 i l) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x j ↦ oneShellTensorAt z m j x i l) hc hm

theorem measurable_oneShellTensorAt_readout {z : Vec d} {m : ℤ}
    (hcont : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j))
    (hpoint : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x))
    {U : Set (Vec d)} (hU : U ⊆ cube z m) (i l : Fin d) :
    Measurable (fun a : ShellField d × U ↦ oneShellTensorAt z m a.1 ⟨a.2.1, hU a.2.2⟩ i l) := by
  have hc (j : ShellField d) : Continuous (fun x : cube z m ↦ oneShellTensorAt z m j x i l) := by
    have H : Continuous (fun x : cube z m ↦ (oneShellTensorAt z m j x : Fin d → Fin d → ℝ)) := hcont j
    exact continuous_pi_iff.1 (continuous_pi_iff.1 H i) l
  have hm (x : cube z m) : Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x i l) := by
    have H : Measurable (fun j : ShellField d ↦ (oneShellTensorAt z m j x : Fin d → Fin d → ℝ)) := hpoint x
    exact measurable_pi_iff.1 (measurable_pi_iff.1 H i) l
  let f (a : ShellField d × U) : cube z m := ⟨a.2.1, hU a.2.2⟩
  have hco : Measurable (Subtype.val : U → Vec d) := measurable_subtype_coe
  have hsnd : Measurable (Prod.snd : ShellField d × U → U) := measurable_snd
  have hf : Measurable f := (hco.comp hsnd).subtype_mk
  have hg : Measurable (fun a : ShellField d × U ↦ (f a, a.1)) := hf.prodMk measurable_fst
  change Measurable (fun a : ShellField d × U ↦ oneShellTensorAt z m a.1 (f a) i l)
  have H := measurable_shellEntryAt_readout (z := z) (m := m) i l hc hm
  have H' := H.comp hg
  exact H' 

theorem oneShellTensor_entry_weighted_integral {z y : Vec d} {m c : ℤ}
    (hU : cube y c ⊆ cube z m) (j : ShellField d)
    (hj : ∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)
    {w : Vec d → ℝ} (hm : Measurable w) (h₀ : ∀ x ∈ cube y c, 0 ≤ w x)
    (i l : Fin d) :
    (∫ x : cube y c, oneShellTensorAt z m j ⟨x.1, hU x.2⟩ i l
      ∂weightedCubeMeasure y c w) =
        volumeAverage (cube y c) (fun x ↦ w x * oneShellTensor z m j x i l) := by
  refine integral_weightedCubeMeasure y c hm h₀ ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hj] with x hx hx'
  exact congrFun (congrFun (hx (hU hx')) i) l

omit [NeZero d] in
theorem integrable_weightedCubeMeasure {y : Vec d} {c : ℤ} {w f : Vec d → ℝ}
    (hm : Measurable w) (h₀ : ∀ x ∈ cube y c, 0 ≤ w x)
    {F : cube y c → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict (cube y c), ∀ hx : x ∈ cube y c, F ⟨x, hx⟩ = f x)
    (hI : IntegrableOn (fun x ↦ w x * f x) (cube y c)) :
    Integrable F (weightedCubeMeasure y c w) := by
  let V := cube y c
  have hV : MeasurableSet V := (Model.cube_isDomain y c).1.measurableSet
  have hfin : volume V ≠ ⊤ := (Model.cube_isDomain y c).2.1.measure_lt_top.ne
  have hvol : volume V ≠ 0 := (ENNReal.toReal_pos_iff.mp
    (by change 0 < (volume (cube y c)).toReal; rw [Prelim.volume_cube_toReal]; positivity)).1.ne'
  have hI' : Integrable (fun x : V ↦ w x.1 * f x.1) (Measure.comap Subtype.val volume) :=
    Integrable.comp_measurable (by rwa [map_comap_subtype_coe hV]) measurable_subtype_coe
  have hm' : Measurable (fun x : V ↦ Real.toNNReal (w x.1)) :=
    continuous_real_toNNReal.measurable.comp (hm.comp measurable_subtype_coe)
  apply (integrable_withDensity_iff_integrable_coe_smul hm').2
  apply (integrable_inv_smul_measure hvol hfin).2
  refine hI'.congr ?_
  filter_upwards [(ae_restrict_iff_subtype hV).mp hf] with x hx
  rw [Real.coe_toNNReal _ (h₀ x.1 x.2), hx x.2, smul_eq_mul]

omit [NeZero d] in
theorem affineFitWeight_measurable (z : Vec d) (c : ℤ) (i : Fin d) :
    Measurable (affineFitWeight z c i) := by
  have H : Continuous (affineFitWeight z c i) := by unfold affineFitWeight; fun_prop
  exact H.measurable

omit [NeZero d] in
theorem affineFitWeight_measure_isProbabilityMeasure (z : Vec d) (c : ℤ) (i : Fin d) :
    IsProbabilityMeasure (weightedCubeMeasure z c (affineFitWeight z c i)) :=
  weightedCubeMeasure_isProbabilityMeasure z c (affineFitWeight_measurable z c i)
    (fun x hx ↦ ((affineFitWeight_normalized z c i).1 x hx).1)
    (affineFitWeight_normalized z c i).2.2

omit [NeZero d] in
theorem integral_spatialAverage_eq_zero {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) (ν : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {F : Ω × U → ℝ} (hF : Measurable F) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∀ x, eLpNorm (fun ω ↦ F (ω, x)) 1 P ≤ B)
    (hc : ∀ x, (∫ ω, F (ω, x) ∂P) = 0) :
    Integrable (fun ω ↦ ∫ x, F (ω, x) ∂ν) P ∧
      (∫ ω, ∫ x, F (ω, x) ∂ν ∂P) = 0 := by
  have hI : Integrable F (P.prod ν) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hF.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : U, B ∂ν := by
        apply lintegral_mono
        intro x
        have hm : Measurable (fun ω : Ω ↦ F (ω, x)) :=
          hF.comp (measurable_id.prodMk measurable_const)
        exact (eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable (μ := P)).symm.trans_le (h x)
      _ < ⊤ := by simpa only [lintegral_const, measure_univ, mul_one]
  refine ⟨hI.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun ω x ↦ F (ω, x)) hI]
  simp only [hc, integral_zero]

end AZCondensed.Slopes
