module

public import AZCondensed.Fresh.AppShell.ShellTensor
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicGreen

/-! Distributional differentiation of the single-shell Dirichlet equation.
Adapted from `AnomalousScaling/Fresh/Shell/Matrix.lean` (shell forcing differentiability). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem shell_grad_test (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ cube z m) :
    (∫ x in cube z m, vecDot (euclideanGradient φ x) (matVecMul (oneShellTensor z m j x) e)) =
      -(∫ x in cube z m, vecDot (euclideanGradient φ x) (matVecMul (j x) e)) := by
  let w := H10Function.ofContDiff (Model.cube_isDomain z m).1 hφ hc hs
  have hw : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function w)) :
    Vec d → Vec d) =ᵐ[volume.restrict (cube z m)] euclideanGradient φ := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 w.toH1Function.gradToHilbertVectorL2,
      w.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  have he := one_shell_tensor_weak z m j e (ZeroTraceSobolev.ofH10Function w)
  calc
    _ = ∫ x in cube z m, vecDot
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function w)) x)
        (matVecMul (oneShellTensor z m j x) e) :=
      integral_congr_ae (hw.mono fun x hx ↦ congrArg (fun v ↦ vecDot v _) hx.symm)
    _ = _ := he.trans (congrArg Neg.neg
      (integral_congr_ae (hw.mono fun x hx ↦ congrArg (fun v ↦ vecDot v _) hx)))

omit [NeZero d] in
private theorem shell_forcing_contDiff (j : ShellField d) (e : Vec d) (i : Fin d) :
    ContDiff ℝ 2 (fun x ↦ matVecMul (j x) e i) := by
  have h (k : Fin d) : ContDiff ℝ 2 (fun x ↦ j x i k) := by
    let L : Mat d →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i k
    exact L.toContinuousLinearMap.contDiff.comp j.contDiff_two
  unfold matVecMul
  exact ContDiff.sum fun k _ ↦ (h k).mul contDiff_const

/-- Equation (4.14). The Laplacian of the shell solution gradient equals minus the gradient of
column divergence in distributions. The identity is tested coordinatewise. -/
theorem one_shell_tensor_distributional_laplacian (z : Vec d) (m : ℤ)
    (j : ShellField d) (e : Vec d) (i : Fin d)
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ cube z m) :
    (∫ x in cube z m, matVecMul (oneShellTensor z m j x) e i * euclideanCoordLaplacian φ x) =
      -(∫ x in cube z m, (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun y ↦ matVecMul (j y) e k) x) * φ x) := by
  let Q := cube z m
  have hQ : IsOpenBoundedConvexDomain Q := by
    rw [show Q = cube z m from rfl, Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  obtain ⟨u, _, hu⟩ := ZeroTraceSobolev.exists_h10Function hQ (oneShellSolution z m j e)
  let p := fun x ↦ matVecMul (oneShellTensor z m j x) e
  let F := fun x ↦ matVecMul (j x) e
  have hp : p =ᵐ[volume.restrict Q] u.toH1Function.grad := by
    apply (oneShellTensor_mulVec_ae z m j e).trans
    rw [← hu]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
      u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  have hcurl (k : Fin d) :
      (∫ x in Q, p x i * euclideanCoordSecondDeriv k k φ x) =
        ∫ x in Q, p x k * euclideanCoordSecondDeriv i k φ x := by
    have h₁ := u.toH1Function.hasWeakPartialDerivOn i (euclideanCoordSecondDeriv k k φ)
      (contDiff_euclideanCoordDeriv (contDiff_euclideanCoordDeriv hφ k) k)
      (hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_euclideanCoordDeriv hc k) k)
      ((tsupport_euclideanCoordSecondDeriv_subset_tsupport k k φ).trans hs)
    have h₂ := u.toH1Function.hasWeakPartialDerivOn k (euclideanCoordSecondDeriv i k φ)
      (contDiff_euclideanCoordDeriv (contDiff_euclideanCoordDeriv hφ i) k)
      (hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_euclideanCoordDeriv hc i) k)
      ((tsupport_euclideanCoordSecondDeriv_subset_tsupport i k φ).trans hs)
    have he : euclideanCoordDeriv i (euclideanCoordSecondDeriv k k φ) =
        euclideanCoordDeriv k (euclideanCoordSecondDeriv i k φ) := by
      change euclideanCoordSecondDeriv k i (euclideanCoordDeriv k φ) = _
      rw [euclideanCoordSecondDeriv_comm_fun (contDiff_euclideanCoordDeriv hφ k) k i]
      change euclideanCoordDeriv k (euclideanCoordSecondDeriv k i φ) = _
      rw [euclideanCoordSecondDeriv_comm_fun hφ k i]
    change (∫ x in Q, u.toH1Function x * euclideanCoordDeriv i (euclideanCoordSecondDeriv k k φ) x) =
      -(∫ x in Q, u.toH1Function.grad x i * euclideanCoordSecondDeriv k k φ x) at h₁
    change (∫ x in Q, u.toH1Function x * euclideanCoordDeriv k (euclideanCoordSecondDeriv i k φ) x) =
      -(∫ x in Q, u.toH1Function.grad x k * euclideanCoordSecondDeriv i k φ x) at h₂
    rw [he] at h₁
    calc
      _ = ∫ x in Q, u.toH1Function.grad x i * euclideanCoordSecondDeriv k k φ x :=
        integral_congr_ae (hp.mono fun x hx ↦ by rw [hx])
      _ = _ := (neg_injective (h₁.symm.trans h₂)).trans
        (integral_congr_ae (hp.mono fun x hx ↦ by rw [hx]))
  have hpi (k l a : Fin d) : Integrable
      (fun x ↦ p x a * euclideanCoordSecondDeriv k l φ x) (volume.restrict Q) := by
    have hmem : MemLp (euclideanCoordSecondDeriv k l φ) 2 (volume.restrict Q) :=
       ((contDiff_euclideanCoordDeriv (contDiff_euclideanCoordDeriv hφ k) l).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_euclideanCoordDeriv hc k) l)).restrict Q
    apply ((u.toH1Function.grad_memL2 a).integrable_mul hmem).congr
    filter_upwards [hp] with x hx
    change u.toH1Function.grad x a * _ = p x a * _
    rw [hx]
  have hFc (k : Fin d) : ContDiff ℝ 2 (fun x ↦ F x k) := shell_forcing_contDiff j e k
  have hFi (k : Fin d) : Integrable
      (fun x ↦ F x k * euclideanCoordSecondDeriv i k φ x) (volume.restrict Q) :=
    (((hFc k).continuous.mul (contDiff_euclideanCoordDeriv (contDiff_euclideanCoordDeriv hφ i) k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_euclideanCoordDeriv hc i) k).mul_left).integrableOn
  have hFpair (k : Fin d) :
      (∫ x in Q, F x k * euclideanCoordSecondDeriv i k φ x) =
        ∫ x in Q, euclideanCoordSecondDeriv k i (fun y ↦ F y k) x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (fun x hx ↦ by
      rw [show euclideanCoordSecondDeriv i k φ x = 0 from
        Function.notMem_support.1 (fun h ↦ hx (hs (support_euclideanCoordSecondDeriv_subset_tsupport i k φ h))), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)), mul_zero])]
    change (∫ x, F x k * euclideanCoordDeriv k (euclideanCoordDeriv i φ) x) = _
    rw [integral_mul_euclideanCoordDeriv_eq_neg_of_contDiff_one
      ((hFc k).of_le (by norm_num)) ((contDiff_euclideanCoordDeriv hφ i).of_le (by simp))
        (hasCompactSupport_euclideanCoordDeriv hc i) k,
      integral_mul_euclideanCoordDeriv_eq_neg_of_contDiff_one
        (contDiff_euclideanCoordDeriv_of_contDiff_succ (n := 1) (by exact_mod_cast hFc k) k)
        (hφ.of_le (by simp)) hc i, neg_neg]
    rfl
  have h := shell_grad_test z m j e (euclideanCoordDeriv i φ) (contDiff_euclideanCoordDeriv hφ i)
    (hasCompactSupport_euclideanCoordDeriv hc i) ((tsupport_euclideanCoordDeriv_subset_tsupport i φ).trans hs)
  change (∫ x in Q, ∑ k, euclideanCoordSecondDeriv i k φ x * p x k) =
    -(∫ x in Q, ∑ k, euclideanCoordSecondDeriv i k φ x * F x k) at h
  simp_rw [mul_comm (euclideanCoordSecondDeriv i _ φ _)] at h
  rw [integral_finsetSum _ (fun k _ ↦ hpi i k k), integral_finsetSum _ (fun k _ ↦ hFi k)] at h
  calc
    _ = ∑ k : Fin d, ∫ x in Q, p x i * euclideanCoordSecondDeriv k k φ x := by
      simp only [p, euclideanCoordLaplacian, Finset.mul_sum]
      exact integral_finsetSum _ fun k _ ↦ hpi k k i
    _ = ∑ k : Fin d, ∫ x in Q, p x k * euclideanCoordSecondDeriv i k φ x :=
      Finset.sum_congr rfl fun k _ ↦ hcurl k
    _ = -(∑ k : Fin d, ∫ x in Q, F x k * euclideanCoordSecondDeriv i k φ x) := h
    _ = _ := by
      simp_rw [hFpair, Finset.sum_mul]
      rw [integral_finsetSum]
      intro k _
      have hd := contDiff_euclideanCoordDeriv_of_contDiff_succ (n := 1) (by exact_mod_cast hFc k) k
      exact (((contDiff_euclideanCoordDeriv_of_contDiff_succ (n := 0) (by exact_mod_cast hd) i).continuous).mul
        hφ.continuous).integrable_of_hasCompactSupport hc.mul_left |>.integrableOn

end AZCondensed
