module

public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Weighted.Basic.Affine

/-!
# The affine observable and the maximal observable

The maximal observable controls the affine one, uniformly over the cutoffs.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling.Root Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The maximal observable controls the affine observable, uniformly over the cutoffs. -/
theorem flatAffineObservable_le_flatObservable {d : ℕ} [NeZero d]
    (σ : ℤ → ℝ) (Cδ ν : ℝ) {n top : ℤ} {v : Window d}
    (hn : n + 2 ≤ v.scale) (e' : Vec d) {p : ℝ} (hp : 0 < p) (ω : ℤ → ShellField d) :
    flatAffineObservable ν n e' p top v ω ≤
      ENNReal.ofReal (chiConstant d ^ p) * flatObservable σ Cδ ν n e' p top v ω := by
  refine Finset.sup_le fun l hl ↦
    (affineObservable_le_maximalObservable σ Cδ e' hp hn (coeffField ν l ω)).trans ?_
  exact mul_le_mul_right (Finset.le_sup (f := fun l ↦
    maximalObservable σ Cδ n e' p v (coeffField ν l ω)) hl) _

end AnomalousScaling.Weighted
