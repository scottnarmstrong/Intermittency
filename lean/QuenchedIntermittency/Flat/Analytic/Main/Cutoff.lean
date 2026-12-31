module

public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import AnomalousScaling.Frozen.Defs.coeffField
public import Mathlib.LinearAlgebra.Matrix.Defs
import IntermittentField.Inviscid.Coarse.ShellSum

/-! # Removing the top shells changes the cutoff

The perturbation in Proposition 9.2(b)(iii) is the negative of the sum of the
shells with indices in the interval from −L (excluded) to zero (included).
-/

public section

open Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Flat

/-- On the closed unit cube, subtracting the top-shell sum at cutoff zero gives
the coefficient at cutoff minus L, at the same viscosity. -/
theorem qiflatC_coeffField_sub_topShellSum
    {d : ℕ} (ν : ℝ) (L : ℕ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (x : Metric.closedBall (0 : Vec d) (1 / 2)) :
    Sub.sub (α := Mat d) (coeffField ν 0 ω x) ((topShellSum L ω).1.1 x) = coeffField ν (-(L : ℤ)) ω x := by
  obtain ⟨_, hcut⟩ | ⟨hn, _⟩ := IntermittentField.ivcoarse_diff_cases ν (-(L : ℤ))
    (by omega) ω
  · have hsum : ((topShellSum L ω).1.1 x : Mat d) = ∑ i ∈ Finset.Ioc (-(L : ℤ)) 0, ω i x := by
      have hreindex : (∑ n ∈ Finset.range L, ω (-(n : ℤ)) x) =
          ∑ i ∈ Finset.Ioc (-(L : ℤ)) 0, ω i x := by
        classical
        refine Finset.sum_bij (fun n _ ↦ -(n : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro n hn
          rw [Finset.mem_range] at hn
          exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
        · intro n _ m _ hnm
          omega
        · intro i hi
          rw [Finset.mem_Ioc] at hi
          refine ⟨(-i).toNat, Finset.mem_range.2 (by omega), by omega⟩
      rw [← hreindex]
      ext i j
      simp only [topShellSum, Submodule.coe_sum, Prod.fst_sum, ContinuousMap.sum_apply]
      simp only [Matrix.sum_apply, Finset.sum_apply]
      rfl
    rw [hsum, ← hcut]
    exact sub_sub_cancel _ _
  · exact (hn hω).elim

end QuenchedIntermittency.Flat
