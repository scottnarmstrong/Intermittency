module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Algsuperdiff.Section3.Cutoff.Finite
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure.Step5SampDefMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The finite-band regularity and jointly measurable column divergence -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Corrector Interfaces.Blocksetup
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure
open scoped Matrix.Norms.Elementwise

/-- The finite shell increments in the centered reinsertion loads are C²
on the classical shell carrier. -/
theorem reinsertion_finite_band_contDiff {d : ℕ} (ω : ShellSequence d) (a b : ℤ) :
    ContDiff ℝ 2 (finiteShellIncrement ω a b : CoeffField d) := by
  have he : (finiteShellIncrement ω a b : CoeffField d) =
      fun x => ∑ k ∈ Finset.Ioc a b, ω k x := funext (finiteShellIncrement_apply ω a b)
  rw [he]
  exact ContDiff.sum fun k _ => (ω k).contDiff_two

private theorem reinsertion_band_entry_derivative {d : ℕ} (a b : ℤ)
    (i j : Fin d) (ω : ShellSequence d) (x v : Vec d) :
    fderiv ℝ (fun y => finiteShellIncrement ω a b y i j) x v =
      ∑ k ∈ Finset.Ioc a b, fderiv ℝ (fun y => ω k y i j) x v := by
  simp only [finiteShellIncrement_apply_entry]
  have h (k : ℤ) : DifferentiableAt ℝ (fun y => ω k y i j) x := by
    have hc : ContDiff ℝ 2 (fun y => ω k y i j) :=
      contDiff_pi.mp (contDiff_pi.mp (ω k).contDiff_two i) j
    exact hc.differentiable (by norm_num) x
  rw [(HasFDerivAt.fun_sum fun k _ => (h k).hasFDerivAt).fderiv]
  exact sum_apply _ _ _

/-- The column divergence of a finite increment is jointly measurable in
the sample and spatial variable. -/
theorem reinsertion_finite_band_divergence_measurable {d : ℕ} (a b : ℤ) :
    Measurable (Function.uncurry (fun ω => blockColumnDivergence (finiteShellIncrement ω a b : CoeffField d))) := by
  refine Measurable.of_eval fun j => ?_
  change Measurable (fun p : ShellSequence d × Vec d => ∑ i : Fin d,
    fderiv ℝ (fun x => finiteShellIncrement p.1 a b x i j) p.2 (basisVec i))
  refine Finset.measurable_sum _ fun i _ => ?_
  simp only [reinsertion_band_entry_derivative]
  refine Finset.measurable_sum _ fun k _ => ?_
  have h : Measurable (fun p : ShellField d × Vec d =>
      fderiv ℝ (fun y => p.1 y i j) p.2 (basisVec i)) :=
    measurable_fderiv_apply_const_with_param ℝ (f := fun (J : ShellField d) y => J y i j)
      (continuous_uncurry_shellField_entry i j) (basisVec i)
  have hpair : Measurable (fun p : ShellSequence d × Vec d => ((p.1 k : ShellField d), p.2)) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
  exact h.comp hpair

/-- The continuous first derivative of the finite band gives continuous
centered loads on every cube where the potential is continuous. -/
theorem reinsertion_finite_band_divergence_continuous {d : ℕ} (ω : ShellSequence d)
    (a b : ℤ) :
    Continuous (blockColumnDivergence (finiteShellIncrement ω a b : CoeffField d)) := by
  refine continuous_pi fun j => ?_
  change Continuous (fun x : Vec d => ∑ i : Fin d,
    fderiv ℝ (fun y => finiteShellIncrement ω a b y i j) x (basisVec i))
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : ContDiff ℝ 2 (fun x => finiteShellIncrement ω a b x i j) := by
    exact (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin d → ℝ) i).comp
      (reinsertion_finite_band_contDiff ω a b))
  exact (hentry.continuous_fderiv (by norm_num)).clm_apply continuous_const

end SpontaneousStochasticity.Reinsert
