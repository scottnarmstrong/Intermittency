module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.BlockLinear.AffineSlope

/-!
# Splitting the linear slope at the child scale

The linear slope is the fit of the upper response minus the fresh slope plus the lower-band
corrections. Equation `e.two.lin` of AZ (09:490–492) further separates the lower-band forcing into
the contribution of the child's affine slope and the fluctuation around it.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- The affine fit on a subcube of a zero-trace function on a larger domain is additive. -/
theorem twoLevel_restricted_affineSlope_add {U : Set (Vec d)} {z : Vec d} {l : ℤ}
    (hVU : cube z l ⊆ U) (u v : ZeroTraceSobolev U) :
    let V := cube z l
    let fit := fun w : ZeroTraceSobolev U ↦ affineSlope V (cube_isDomain z l)
      ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVU le_rfl) |>.toLp w.toL2)
    fit (u + v) = fit u + fit v := by
  intro V fit
  let r (w : ZeroTraceSobolev U) : ScalarL2 V :=
    ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVU le_rfl)).toLp w.toL2
  have hrw (w : ZeroTraceSobolev U) : r w =ᵐ[volume.restrict V] w.toL2 :=
    MemLp.coeFn_toLp _
  have hr : r (u + v) = r u + r v := by
    apply Lp.ext
    have huv : (u + v : ZeroTraceSobolev U).toL2 = u.toL2 + v.toL2 :=
      map_add ZeroTraceSobolev.toL2 u v
    have huv' : (u + v : ZeroTraceSobolev U).toL2 =ᵐ[volume.restrict V]
        fun x ↦ u.toL2 x + v.toL2 x := by
      rw [huv]
      exact ae_restrict_of_ae_restrict_of_subset hVU (Lp.coeFn_add _ _)
    filter_upwards [hrw (u + v), hrw u, hrw v, Lp.coeFn_add (r u) (r v), huv'] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
  change affineSlope V (cube_isDomain z l) (r (u + v)) = _
  rw [hr]
  simpa only [one_smul] using Model.affineSlope_smul_add (cube_isDomain z l) 1 (r u) (r v)

/-- The linear slope is the fit of the upper response minus the fresh slope, plus the difference
of the fits of the parent and child lower-band responses. -/
theorem matVecMul_twoLinearSlope_eq_fit_add (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    letI := neZero_of_model M
    let z := latticePt n (0 : Fin d → ℤ)
    let U := cube z m
    let W := cube (latticePt n i.1.1) L
    let V := cube (latticePt n i.1.2) L'
    let hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    let hWU : W ⊆ U :=
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    let fit := fun u : ZeroTraceSobolev U ↦ affineSlope V (cube_isDomain (latticePt n i.1.2) L')
      (((Lp.memLp u.toL2).mono_measure (Measure.restrict_mono (hVW.trans hWU) le_rfl)).toLp u.toL2)
    let fit₁ := fun u : ZeroTraceSobolev W ↦ affineSlope V (cube_isDomain (latticePt n i.1.2) L')
      (((Lp.memLp u.toL2).mono_measure (Measure.restrict_mono hVW le_rfl)).toLp u.toL2)
    matVecMul (twoLinearSlope M hs c i ω) ξ =
      (fit (twoPsi M n L m ω ξ) - matVecMul (blockFresh M hs i ω) ξ) +
        (fit (twoZeta M n c L m ω ξ) - fit₁ (twoZetaOne M hs c i ω ξ)) := by
  intro z U W V hVW hWU fit fit₁
  have := neZero_of_model M
  let r (w : ZeroTraceSobolev U) : ScalarL2 V :=
    ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono (hVW.trans hWU) le_rfl)).toLp w.toL2
  let r₁ (w : ZeroTraceSobolev W) : ScalarL2 V :=
    ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVW le_rfl)).toLp w.toL2
  let u := twoPsi M n L m ω ξ
  let ζ := twoZeta M n c L m ω ξ
  let ζ₁ := twoZetaOne M hs c i ω ξ
  have hL2 : twoLinearCorrection M hs c i ω ξ = r u + r ζ - r₁ ζ₁ := by
    apply Lp.ext
    have hr (w : ZeroTraceSobolev U) : r w =ᵐ[volume.restrict V] w.toL2 :=
      MemLp.coeFn_toLp _
    have hr₁ (w : ZeroTraceSobolev W) : r₁ w =ᵐ[volume.restrict V] w.toL2 :=
      MemLp.coeFn_toLp _
    filter_upwards [coeFn_twoLinearCorrection M hs c i ω ξ, hr u, hr ζ, hr₁ ζ₁,
      Lp.coeFn_add (r u) (r ζ), Lp.coeFn_sub (r u + r ζ) (r₁ ζ₁)]
      with p hp hu hz hz₁ ha' hs'
    rw [hp, hs', Pi.sub_apply, ha', Pi.add_apply, hu, hz, hz₁]
  let S := affineSlope V (cube_isDomain (latticePt n i.1.2) L')
  have hadd (u' v' : ScalarL2 V) : S (u' + v') = S u' + S v' := by
    simpa only [one_smul] using
      Model.affineSlope_smul_add (cube_isDomain (latticePt n i.1.2) L') 1 u' v'
  have hsub (u' v' : ScalarL2 V) : S (u' - v') = S u' - S v' := by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  rw [matVecMul_twoLinearSlope, hL2]
  change S (r u + r ζ - r₁ ζ₁) - matVecMul (blockFresh M hs i ω) ξ =
    S (r u) - matVecMul (blockFresh M hs i ω) ξ + (S (r ζ) - S (r₁ ζ₁))
  rw [hsub, hadd]
  abel

end AnomalousScaling.TwoLevel
