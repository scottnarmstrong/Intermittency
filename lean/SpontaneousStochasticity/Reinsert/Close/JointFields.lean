module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import Algsuperdiff.Section3.Cutoff.Limit
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.CutoffMoments

/-! # Joint measurability of the stationary fields used in convolution -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Gauge Algsuperdiff.Section3.Cutoff
open scoped ENNReal

/-- A retained stationary shell sum is jointly measurable in its sample
and its spatial variable. -/
theorem reinsertion_retained_field_joint {d : ℕ} (b : ℤ) (o f : Finset ℤ) :
    Measurable (fun p : ShellSequence d × Vec d => Blocks.retainedShellSum b o f p.1 p.2) := by
  let value := fun ω : ShellSequence d => Blocks.retainedShellSum b o f ω 0
  have hv : Measurable value :=
    (measurable_pi_apply (0 : Vec d)).comp (Blocks.retainedShellSum_measurable_realization (d := d) b o f)
  have he : (fun p : ShellSequence d × Vec d => Blocks.retainedShellSum b o f p.1 p.2) =
      Function.uncurry (shellRealization value) := by
    funext p
    simp only [Function.uncurry, shellRealization, value, Blocks.retainedShellSum_translate, zero_add]
  rw [he]
  exact measurable_shellRealization hv

/-- The finite increments have the same jointly measurable stationary
realization as the retained sums. -/
theorem reinsertion_finite_field_joint {d : ℕ} (a b : ℤ) :
    Measurable (fun p : ShellSequence d × Vec d => finiteShellIncrement p.1 a b p.2) := by
  let value := fun ω : ShellSequence d => finiteShellIncrement ω a b (0 : Vec d)
  have hv : Measurable value :=
    (measurable_pi_apply (0 : Vec d)).comp (Blocks.finiteShellIncrement_measurable_realization (d := d) a b)
  have he : (fun p : ShellSequence d × Vec d => finiteShellIncrement p.1 a b p.2) =
      Function.uncurry (shellRealization value) := by
    funext p
    simp only [Function.uncurry, shellRealization, value, finiteShellIncrement_apply,
      shellReg, Algsuperdiff.Frozen.Assumptions.ShellField.forgetShell_apply,
      Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence_apply,
      Algsuperdiff.Frozen.Assumptions.ShellField.translate_apply, zero_add]
  rw [he]
  exact measurable_shellRealization hv

/-- The affine slope plus the stationary corrector gradient is jointly
measurable on the shell and spatial product. -/
theorem reinsertion_block_gradient_joint {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F : ShellGradientL2 P) :
    Measurable (Function.uncurry (Interfaces.Energy.blockGradientRealization e F)) :=
  measurable_const.add ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable F).measurable))

/-- The actual cutoff coefficient, including on an oriented regular
sample, is a jointly measurable field. -/
theorem reinsertion_regular_cutoff_joint {d : ℕ} {γ : ℝ} (hg : 0 < γ) (ν : ℝ) (m : ℤ)
    (T : OmegaReg d γ → OmegaReg d γ) (hT : Measurable T) :
    Measurable (Function.uncurry (fun ω => (coefficientCutoff ν m
      (cutoffSampleOfOmegaReg hg (T ω)) : CoeffField d))) := by
  have hpair : Measurable (fun p : OmegaReg d γ × Vec d => ((T p.1).1, p.2)) :=
    ((measurable_subtype_coe.comp hT).comp measurable_fst).prodMk measurable_snd
  have hh := (measurable_const (a := ν • (1 : Mat d))).add
    ((reinsertion_retained_field_joint (d := d) m ∅ ∅).comp hpair)
  convert hh using 1
  funext p
  change coefficientCutoff ν m (cutoffSampleOfOmegaReg hg (T p.1)) p.2 =
    ν • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ (T p.1).1 p.2
  rw [coefficientCutoff_apply, Blocks.retainedShellSum_eq_abk_cutoff hg]

/-- Joint measurability of the spatial realization of the difference
of two stationary gradients of the same slope. -/
theorem reinsertion_correction_gradient_joint {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (F F₀ : ShellGradientL2 P) :
    Measurable (Function.uncurry (fun ω x =>
      (shellRealization F ω x).toVec - (shellRealization F₀ ω x).toVec)) :=
  ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable F).measurable)).sub
  ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable F₀).measurable))

/-- The affine slopes cancel in the weak gradient of the local
correction on the observation cube. -/
theorem reinsertion_local_correction_gradient {d : ℕ} {Q : Set (Vec d)}
    {P : ProbabilityMeasure (ShellSequence d)} (e : Vec d) (F F₀ : ShellGradientL2 P)
    (ω : ShellSequence d) (u v : H1Function Q)
    (hu : Interfaces.Energy.isBlockPotentialOn e F ω u)
    (hv : Interfaces.Energy.isBlockPotentialOn e F₀ ω v) :
    (u - v).grad =ᵐ[volume.restrict Q] fun x =>
      (shellRealization F ω x).toVec - (shellRealization F₀ ω x).toVec := by
  filter_upwards [hu, hv] with x hx hy
  rw [H1Function.sub_grad]
  change u.grad x - v.grad x = _
  rw [hx, hy]
  change e + _ - (e + _) = _
  rw [add_sub_add_comm, sub_self, zero_add]

end SpontaneousStochasticity.Reinsert
