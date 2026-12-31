module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Homogenization.Geometry.ConvexDomain
import SpontaneousStochasticity.Perturb.SkewDivergence
import Homogenization.Sobolev.W1p.BasicLemmas

/-! # Signed recentering of the load on a local block window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- On a bounded convex window the classical column divergence agrees with
the Sobolev divergence in the signed weak-equation transfer of
`sections/05-contraction.tex:454,494,513`. -/
theorem localBlock_recenteredLoad {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (A : CoeffField d)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (H : CoeffField d) (hH : ContDiff ℝ 1 H)
    (hskew : ∀ x, (H x).transpose = -H x)
    (F : Vec d → Vec d) (hF : MemVectorL2 U F) (w : H1Function U) :
    IsDivFormWeakSolutionOn (fun x => A x + H x) U w F ↔
      IsDivFormWeakSolutionOn A U w
        (fun x => F x + (w x - volumeAverage U w.toFun) • blockColumnDivergence H x) := by
  let W (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU
      (contDiff_pi.mp (contDiff_pi.mp hH i) j)
  have hd (x : Vec d) (i j k : Fin d) :
      (W i j).grad x k = fderiv ℝ (fun y => H y i j) x (basisVec k) := rfl
  have hW : ∀ᵐ x ∂volume.restrict U, matTranspose (fun i j => W i j x) =
      -(show Mat d from fun i j => W i j x) := Filter.Eventually.of_forall fun x => hskew x
  have heq : (fun x => A x + (show Mat d from fun i j => W i j x)) =
      (fun x => A x + H x) := rfl
  have hdiv (x : Vec d) : (fun j => ∑ i, (W i j).grad x i) = blockColumnDivergence H x := by
    funext j
    change (∑ i, (W i j).grad x i) =
      ∑ i, Algsuperdiff.Section3.Provider.Corrector.coordDeriv (fun y => H y i j) i x
    exact Finset.sum_congr rfl fun i _ => hd x i j i
  have h := Perturb.perturb_skew_divergence hU.isOpen hU.isBoundedDomain.isBounded W hW
    (volumeAverage U w.toFun) w A F hA hF
  simpa only [heq, hdiv] using h

/-- For the adjoint coefficient, the same transfer subtracts the centered
column-divergence load, as in `sections/05-contraction.tex:513`. -/
theorem localBlock_recenteredLoad_adjoint {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (A : CoeffField d)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (H : CoeffField d) (hH : ContDiff ℝ 1 H)
    (hskew : ∀ x, (H x).transpose = -H x)
    (F : Vec d → Vec d) (hF : MemVectorL2 U F) (w : H1Function U) :
    IsDivFormWeakSolutionOn (fun x => A x - H x) U w F ↔
      IsDivFormWeakSolutionOn A U w
        (fun x => F x - (w x - volumeAverage U w.toFun) • blockColumnDivergence H x) := by
  have hneg (x : Vec d) : (-H x).transpose = -(-H x) := by rw [Matrix.transpose_neg, hskew]
  have hdiv (x : Vec d) : blockColumnDivergence (fun y => -H y) x =
      -blockColumnDivergence H x := by
    funext j
    change (∑ i, Algsuperdiff.Section3.Provider.Corrector.coordDeriv (fun y => -H y i j) i x) =
      -(∑ i, Algsuperdiff.Section3.Provider.Corrector.coordDeriv (fun y => H y i j) i x)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (Algsuperdiff.Section3.Provider.Corrector.coordDeriv_neg (fun y => H y i j) i) x
  simpa only [hdiv, smul_neg, ← sub_eq_add_neg] using
    localBlock_recenteredLoad hU A hA (fun x => -H x) hH.neg hneg F hF w

end SpontaneousStochasticity.LocalBlock
