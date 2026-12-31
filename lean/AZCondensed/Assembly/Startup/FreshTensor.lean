module

public import AZCondensed.Defs.Interface.FreshTensorAt
public import AZCondensed.Defs.Interface.ShellTensor
import AZCondensed.Local.Iteration2.FreshShells
import AZCondensed.Local.Response.TensorAt
import AZCondensed.Fresh.AppShell.Representative
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Local.Response.GradientRepresentative

/-! The weak and pointwise finite-shell representations used in startup. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

theorem startup_freshTensor_eq_sum_oneShellTensor {d : ℕ} [NeZero d]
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
  let S := Finset.Ioc (m - (g : ℤ)) m
  let c := (sigmaBar M (m - g))⁻¹
  let Q := cube z m
  have hQ : IsOpen Q := (Model.cube_isDomain z m).1
  have hweak : freshTensor M z m g ω =ᵐ[volume.restrict Q]
      fun x ↦ c • ∑ k ∈ S, oneShellTensor z m (ω k) x := by
    have hcols := ae_all_iff.2 fun j : Fin d ↦
      Local.Iteration2.freshTensor_mulVec_eq_sum_oneShellTensor_of_inputs
        (fun U hU ↦ dirichlet_map_linear_measurable U hU) M z m g ω (Pi.single j 1)
    filter_upwards [hcols] with x hx
    apply Matrix.ext
    intro i j
    have h := congrFun (hx j) i
    simpa [matVecMul_single, Matrix.smul_apply, Matrix.sum_apply] using h
  let F : Q → Mat d := fun x ↦ c • ∑ k ∈ S, oneShellTensorAt z m (ω k) x
  have hF : Continuous F :=
    (continuous_finsetSum S fun k _ ↦ (one_shell_tensor_at_continuous_ae_eq z m (ω k)).1).const_smul c
  have heq : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ Q, F ⟨x, hx⟩ = freshTensor M z m g ω x := by
    filter_upwards [hweak, (ae_ball_iff S.countable_toSet).2 fun k _ ↦
      (one_shell_tensor_at_continuous_ae_eq z m (ω k)).2] with x hw hs hx
    exact (congrArg (c • ·) (Finset.sum_congr rfl fun k hk ↦ hs k hk hx)).trans hw.symm
  have hpoint : freshTensorAt M z m g ω = F := by
    funext x
    apply Matrix.ext
    intro i j
    let G (y : Vec d) : ℝ := if hy : y ∈ Q then F ⟨y, hy⟩ i j else 0
    have hG : ContinuousOn G Q := continuousOn_iff_continuous_domRestrict.2
      (((continuous_apply j).comp ((continuous_apply i).comp hF)).congr fun y ↦ by
        simp [Set.domRestrict, G, y.property]; rfl)
    have hGae : (fun y ↦ freshTensor M z m g ω y i j) =ᵐ[volume.restrict Q] G := by
      filter_upwards [heq, ae_restrict_mem hQ.measurableSet] with y he hy
      simpa only [G, dite_eq_left hy] using congrFun (congrFun (he hy).symm i) j
    change shrinkingAverageLimit (fun y ↦ freshTensor M z m g ω y i j) x = F x i j
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hQ x x.property
    have hsub' := (euclideanBall_subset_metricBall hr).trans hsub
    rw [shrinkingAverageLimit_eq_of_local hr (hG.mono hsub')
      (ae_restrict_of_ae_restrict_of_subset hsub' hGae.symm)]
    simp [G]
  exact ⟨hweak, hpoint.symm ▸ hF, Local.Response.freshTensorAt_ae_eq M z m g ω, congrFun hpoint⟩

end AZCondensed.Assembly
