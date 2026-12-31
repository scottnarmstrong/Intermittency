module

public import IntermittentField.Exponents.Projections.Face
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Inviscid.Limit.Linear
public import AnomalousScaling.Frozen.Defs.solutionFun
import IntermittentField.Ext.Local.Poincare
import IntermittentField.Exponents.Dimension.Cells
import AnomalousScaling.LocalStability.Exact.Adjoint
import Mathlib.Topology.TietzeExtension
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The face gradient of a solution is its cell matrix

The continuous representative of a viscous solution gives the same face gradient as the
mean weak gradient, also on the entire solution cube. At zero viscosity the face formula
is the definition of the inviscid cell matrix.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The `k`-th column is the face gradient of any continuous representative of the viscous solution,
including when the averaging cube is the entire solution cube. -/
theorem scale_cubeMatrix_col_eq_faceGrad_h1 {m : ℤ} {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {z c : Vec d} {n : ℤ} (hQ : cube c n ⊆ cube z m) (k : Fin d) {v : Vec d → ℝ}
    (hvc : ContinuousOn v (closure (cube c n)))
    (hva : v =ᵐ[volume.restrict (cube c n)]
      TwoLevel.solutionFun (cube z m) (cube_isDomain z m) (coeffField ν.1 m ω)
        (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain z m).2.1) (Pi.single k 1) 0) :
    (fun i ↦ cubeMatrix ν.2 m z (cube c n) ω i k) = cubeFaceGrad c n v := by
  let ξ : Vec d := Pi.single k 1
  have ha := coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain z m).2.1
  obtain ⟨u, -, hfun, hgrad, -⟩ :=
    Weighted.exists_h1_of_isWeakSolution (LocalStability.isOpenBoundedConvexDomain_cube z m)
      ((eq_solution_iff _ (cube_isDomain z m) _ ha ξ 0 _).1 rfl)
  let w := u.restrict (cube_isDomain c n).1 hQ
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq isClosed_closure ⟨_, hvc.domRestrict⟩
  have heq : EqOn V v (closure (cube c n)) := fun x hx ↦
    congrArg (fun g : C(closure (cube c n), ℝ) ↦ g ⟨x, hx⟩) hV
  have hQm := (cube_isDomain c n).1.measurableSet
  have hVv : V =ᵐ[volume.restrict (cube c n)] v :=
    (ae_restrict_mem hQm).mono fun _ hx ↦ heq (subset_closure hx)
  have hw : w.toFun =ᵐ[volume.restrict (cube c n)] V :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hQ hfun) (hVv.trans hva).symm
  have hface : cubeFaceGrad c n V = cubeFaceGrad c n v := by
    funext i
    have hr : 0 < (3 : ℝ) ^ n / 2 := by positivity
    have hs (t : ℝ) (ht : t ∈ Icc (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2)) :
        cubeFaceAvg c n i t V = cubeFaceAvg c n i t v := by
      unfold cubeFaceAvg volumeAverage
      congr 1
      refine setIntegral_congr_fun hQm fun x hx ↦ heq ?_
      rw [Dimension.cube_eq_ball, Metric.mem_ball, dist_pi_lt_iff hr] at hx
      rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_pi_le_iff hr.le]
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [Function.update_of_ne hj]
        exact (hx j).le
    simp only [cubeFaceGrad]
    rw [hs _ ⟨by linarith only [hr], le_rfl⟩, hs _ ⟨le_rfl, by linarith only [hr]⟩]
  rw [← hface, exlocal_faceGrad_eq c n w V.continuous hw]
  funext i
  simp only [cubeMatrix, Matrix.of_apply, AnomalousScaling.cubeAverage, volumeAverageVec, volumeAverage]
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hQ hgrad).mono fun x hx ↦
    congrFun hx.symm i)

/-- The `k`-th column of `𝔹_Q^{(m,ν)}` is the face gradient of every continuous representative `v` of `u^ν_m[e_k]` equal
to `ℓ_{e_k}` off `□_m`. -/
theorem scale_cubeMatrix_col_eq_faceGrad {m : ℤ} {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {c : Vec d} {n : ℤ} (hQ : cube c n ⊆ cube 0 m) (k : Fin d) {v : Vec d → ℝ} (hvc : Continuous v)
    (hv0 : ∀ x ∉ cube (0 : Vec d) m, v x = vecDot (Pi.single k 1 : Vec d) x)
    (hva : v =ᵐ[volume.restrict (cube 0 m)] ivlim_sol m (Pi.single k 1) ω ν) :
    (fun i ↦ cubeMatrix ν.2 m 0 (cube c n) ω i k) = cubeFaceGrad c n v := by
  have _ := hv0
  exact scale_cubeMatrix_col_eq_faceGrad_h1 hQ k hvc.continuousOn
    (ae_restrict_of_ae_restrict_of_subset hQ hva)

end IntermittentField
