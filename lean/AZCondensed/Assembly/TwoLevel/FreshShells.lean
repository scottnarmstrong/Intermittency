module

public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
import AZCondensed.Local.Iteration2.FreshShells
import AZCondensed.Local.Response.GradientRepresentative
import AZCondensed.Fresh.AppShell.Representative
import AZCondensed.Prelim.DeGiorgi.DirichletMap

/-! The finite-shell gradient identity and its continuous interior representative. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Assembly.TwoLevel

theorem fresh_tensor_eq_sum_one_shell_tensor {d : ℕ} [NeZero d]
    (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d) :
    (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
    Continuous (freshTensorAt M z m g ω) ∧
    (∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
    (∀ x : cube z m, freshTensorAt M z m g ω x =
      (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x) := by
  classical
  let Q := cube z m
  let I := Finset.Ioc (m - (g : ℤ)) m
  let σ := (sigmaBar M (m - g))⁻¹
  let S : Q → Mat d := fun x ↦ σ • ∑ k ∈ I, oneShellTensorAt z m (ω k) x
  have hQ : IsOpen Q := (Model.cube_isDomain z m).1
  have hweak : freshTensor M z m g ω =ᵐ[volume.restrict Q]
      fun x ↦ σ • ∑ k ∈ I, oneShellTensor z m (ω k) x := by
    have hcol (j : Fin d) :=
      Local.Iteration2.freshTensor_mulVec_eq_sum_oneShellTensor_of_inputs
        (fun U hU ↦ dirichlet_map_linear_measurable U hU) M z m g ω (Pi.single j 1)
    filter_upwards [ae_all_iff.2 hcol] with x hx
    ext i j
    have hsingle (A : Mat d) : matVecMul A (Pi.single j 1) = fun l ↦ A l j :=
      Matrix.mulVec_single_one A j
    have h := congrFun (hx j) i
    simpa only [hsingle, Pi.smul_apply, Finset.sum_apply,
      Matrix.smul_apply, Matrix.sum_apply, I, σ] using h
  have hshell (k : ℤ) := one_shell_tensor_at_continuous_ae_eq z m (ω k)
  have hS : Continuous S := by
    dsimp only [S]
    exact (continuous_finsetSum I fun k _ ↦ (hshell k).1).const_smul σ
  have hSweak : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ Q, S ⟨x, hx⟩ = freshTensor M z m g ω x := by
    filter_upwards [hweak, ae_all_iff.2 fun k ↦ (hshell k).2] with x hx hshellx hxQ
    rw [hx]
    simp only [S, hshellx]
  have hpoint (x : Q) : freshTensorAt M z m g ω x = S x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ x.1 x.2
    have hsub : euclideanBall x.1 r ⊆ Q := (euclideanBall_subset_metricBall hr).trans hball
    let T : Vec d → Mat d := fun y ↦ if hy : y ∈ Q then S ⟨y, hy⟩ else 0
    have hT : ContinuousOn T Q := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Q.domRestrict T = S := funext fun y ↦ by simp [T, y.2]
      rwa [he]
    ext i j
    have hTij : ContinuousOn (fun y ↦ T y i j) Q :=
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hT))
    have hEq : (fun y ↦ freshTensor M z m g ω y i j) =ᵐ[volume.restrict (euclideanBall x.1 r)]
        fun y ↦ T y i j := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hSweak,
        ae_restrict_mem (isOpen_euclideanBall _ _).measurableSet] with y hy hyB
      simpa only [T, dite_eq_left (hsub hyB)] using congrFun (congrFun (hy (hsub hyB)).symm i) j
    change shrinkingAverageLimit (fun y ↦ freshTensor M z m g ω y i j) x.1 = S x i j
    rw [shrinkingAverageLimit_eq_of_local hr (hTij.mono hsub) hEq.symm]
    simp only [T, dite_eq_left x.2]
  refine ⟨hweak, (funext hpoint : freshTensorAt M z m g ω = S) ▸ hS, ?_, hpoint⟩
  exact hSweak.mono fun x hx hxQ ↦ (hpoint ⟨x, hxQ⟩).trans (hx hxQ)

end AZCondensed.Assembly.TwoLevel
