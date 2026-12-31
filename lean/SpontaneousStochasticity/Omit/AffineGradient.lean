module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Grad.Realization
public import SpontaneousStochasticity.Grad.BoundedSolve
public import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.HighContrast.Coupled.WeakForm

/-! # Jointly measurable realizations of the affine and remainder gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy

/-- The basis expansion with a sample-dependent slope, before taking
any spatial or sample averages. -/
noncomputable abbrev omissionAffineGradient {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (p : ShellSequence d → Vec d) (F : Fin d → ShellGradientL2 P)
    (ω : ShellSequence d) (x : Vec d) : Vec d :=
  ∑ i, p ω i • blockGradientRealization (basisVec i) (F i) ω x

/-- Joint measurability of the actual full stationary gradient. -/
theorem omission_measurable_block_gradient {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F : ShellGradientL2 P) :
    Measurable (Function.uncurry (blockGradientRealization e F)) := by
  have ht : Continuous (HilbertVec.toVec : HilbertVec d → Vec d) := PiLp.continuous_ofLp 2 _
  exact measurable_const.add (ht.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable F).measurable))

/-- Joint measurability of the affine gradient for the actual box slope. -/
theorem omission_measurable_affine_gradient {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {p : ShellSequence d → Vec d} (hp : Measurable p) (F : Fin d → ShellGradientL2 P) :
    Measurable (Function.uncurry (omissionAffineGradient p F)) := by
  change Measurable (fun pair : ShellSequence d × Vec d =>
    ∑ i, p pair.1 i • blockGradientRealization (basisVec i) (F i) pair.1 pair.2)
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp (hp.comp measurable_fst)).smul
    (omission_measurable_block_gradient (basisVec i) (F i))

/-- On any common window, the abstract Sobolev affine function has
the same gradient as its explicit measurable realization. -/
theorem omission_affine_gradient_ae {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {U : Set (Vec d)} (p : ShellSequence d → Vec d) (F : Fin d → ShellGradientL2 P)
    (ω : ShellSequence d) (ui : Fin d → H1Function U)
    (hu : ∀ i, isBlockPotentialOn (basisVec i) (F i) ω (ui i)) :
    (∑ i, p ω i • ui i : H1Function U).grad =ᵐ[volume.restrict U] omissionAffineGradient p F ω := by
  have H := ae_all_iff.2 hu
  filter_upwards [H] with x hx
  simp only [H1Function.sum_grad, H1Function.smul_grad, hx, omissionAffineGradient]

end SpontaneousStochasticity.Omit
