module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Perturb.SkewDivergence
import Homogenization.Sobolev.W1p.BasicLemmas

/-! # The classical column divergence as a Sobolev load -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Corrector
open scoped ENNReal Matrix.Norms.Elementwise

private theorem skewLoad_memLpOn_entry {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {A : CoeffField d} (hA : Continuous A) (i j : Fin d) :
    MemLpOn U ∞ (fun x => A x i j) := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hc : Continuous (fun x => A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- Removing a smooth skew coefficient from a homogeneous equation
produces the centered column-divergence load on the same cube. -/
theorem block_skewLoad_of_homogeneous {d : ℕ} {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {A B : CoeffField d} (hA : Continuous A) (hB : ContDiff ℝ 1 B)
    (hskew : ∀ x, (B x).transpose = -B x) (σ : ℝ) (u : H1Function U)
    (hu : IsDivFormWeakSolutionOn (fun x => A x + σ • B x) U u 0) :
    IsDivFormWeakSolutionOn A U u
      (fun x => (σ * (u x - volumeAverage U u.toFun)) •
        Interfaces.Blocksetup.blockColumnDivergence B x) := by
  let H : Fin d → Fin d → W1pFunction U ∞ := fun i j =>
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU
      ((contDiff_const (c := σ)).mul
        ((contDiff_pi.mp ((contDiff_pi.mp hB) i)) j))
  have hH (x : Vec d) : (show Mat d from fun i j => H i j x) = σ • B x := rfl
  have hskew' : ∀ᵐ x ∂volume.restrict U,
      matTranspose (fun i j => H i j x) = -(show Mat d from fun i j => H i j x) :=
    Filter.Eventually.of_forall fun x => by
      rw [hH]
      change (σ • B x).transpose = -(σ • B x)
      rw [Matrix.transpose_smul, hskew, smul_neg]
  have hsol := (Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded
    H hskew' (volumeAverage U u.toFun) u A 0 (skewLoad_memLpOn_entry hU hA) MemLp.zero').mp hu
  have hdiv (x : Vec d) : (fun j => ∑ i, (H i j).grad x i) =
      σ • Interfaces.Blocksetup.blockColumnDivergence B x := by
    funext j
    change (∑ i, (H i j).grad x i) = σ * ∑ i, coordDeriv (fun y => B y i j) i x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (fun y => σ * B y i j) x (basisVec i) = σ * coordDeriv (fun y => B y i j) i x
    have hc : DifferentiableAt ℝ (fun y => B y i j) x :=
      (((contDiff_pi.mp ((contDiff_pi.mp hB) i)) j).differentiable (by simp)) x
    rw [coordDeriv, fderiv_const_mul hc]
    rfl
  change IsDivFormWeakSolutionOn A U u (fun x => 0 +
    (u x - volumeAverage U u.toFun) • (fun j => ∑ i, (H i j).grad x i)) at hsol
  simpa only [zero_add, hdiv, smul_smul, mul_comm (σ : ℝ)] using hsol

end SpontaneousStochasticity.Energygood
