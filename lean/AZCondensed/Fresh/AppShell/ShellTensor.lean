module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Model.Basic.Domains
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.DirichletMap.Linearity

/-! The single-shell Dirichlet field introduced in Section 4, and its weak equation. Adapted from
`AnomalousScaling/Fresh/Shell/Matrix.lean`. -/

@[expose] public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

theorem oneShell_memLp_forcing {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (j : ShellField d) (e : Vec d) : MemLp (fun y ↦ matVecMul (j y) e) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hc : Continuous (fun y ↦ matVecMul (j y) e) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun y ↦ ∑ l, j y i l * e l)
    exact continuous_finsetSum _ fun l _ ↦
      (((continuous_apply l).comp ((continuous_apply i).comp j.1.1.continuous)).mul continuous_const)
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))

theorem oneShell_identity_elliptic (U : Set (Vec d)) :
    IsUniformlyElliptic U (fun _ ↦ (1 : Mat d)) := by
  refine ⟨fun i k ↦ memLp_top_const ((1 : Mat d) i k), 1, one_pos,
    ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
  have h : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
  rw [h, one_mul, vecNormSq]

/-- The zero-trace solution `F(Q,0,j e,I)` in the paper. -/
def oneShellSolution [NeZero d] (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d) :
    ZeroTraceSobolev (cube z m) :=
  solutionZeroTrace (cube z m) ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
    (fun _ ↦ 1) (oneShell_identity_elliptic _) 0
    ((oneShell_memLp_forcing (Model.cube_isDomain z m).2.1 j e).toLp _)

variable [NeZero d]

theorem one_shell_tensor_entry (z : Vec d) (m : ℤ) (j : ShellField d)
    (x : Vec d) (i k : Fin d) :
    oneShellTensor z m j x i k = hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1))) x i := rfl

theorem oneShellTensor_mulVec_ae (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d) :
    (fun x ↦ matVecMul (oneShellTensor z m j x) e) =ᵐ[volume.restrict (cube z m)]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j e)) := by
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1,
    (Model.cube_isDomain z m).2.1⟩
  let F (e : Vec d) := (oneShell_memLp_forcing hU.2 j e).toLp (fun y ↦ matVecMul (j y) e)
  have hF (e : Vec d) : F e =ᵐ[volume.restrict U] fun y ↦ matVecMul (j y) e :=
    (oneShell_memLp_forcing hU.2 j e).coeFn_toLp
  have hlin (c : ℝ) (e f : Vec d) : F (c • e + f) = c • F e + F f := by
    apply Lp.ext
    filter_upwards [hF (c • e + f), hF e, hF f, Lp.coeFn_add (c • F e) (F f),
      Lp.coeFn_smul c (F e)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₅, Pi.smul_apply, h₂, h₃]
    exact (Matrix.mulVec_add _ _ _).trans (congrArg (· + (j x).mulVec f) (Matrix.mulVec_smul _ _ _))
  have hsol (c : ℝ) (e f : Vec d) : oneShellSolution z m j (c • e + f) =
      c • oneShellSolution z m j e + oneShellSolution z m j f := by
    unfold oneShellSolution
    change solutionZeroTrace U hU _ (oneShell_identity_elliptic U) 0 (F (c • e + f)) =
      c • solutionZeroTrace U hU _ (oneShell_identity_elliptic U) 0 (F e) +
        solutionZeroTrace U hU _ (oneShell_identity_elliptic U) 0 (F f)
    rw [hlin]
    simpa only [smul_zero, zero_add] using
      (DirichletMap.solution_smul_add hU (oneShell_identity_elliptic U) c 0 0 (F e) (F f)).1
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  have hGzero : G (oneShellSolution z m j 0) = 0 := by
    have h := hsol 1 0 0
    simp only [one_smul, add_zero, left_eq_add] at h
    rw [h, map_zero]
  let L : Vec d →ₗ[ℝ] VectorL2 U :=
    { toFun := fun e ↦ G (oneShellSolution z m j e)
      map_add' := fun a b ↦ by simpa only [one_smul, map_add] using congrArg G (hsol 1 a b)
      map_smul' := fun c a ↦ by
        simpa only [add_zero, map_add, map_smul, hGzero, RingHom.id_apply] using congrArg G (hsol c a 0) }
  have he : e = ∑ k : Fin d, e k • Pi.single k 1 := by
    ext i
    simp [Pi.single_apply]
  have hsum : L e = ∑ k : Fin d, e k • L (Pi.single k 1) := by
    conv_lhs => rw [he]
    rw [map_sum]
    simp only [map_smul]
  have hsmul : ∀ᵐ x ∂volume.restrict U, ∀ k : Fin d,
      (e k • L (Pi.single k 1)) x = e k • L (Pi.single k 1) x :=
    ae_all_iff.2 fun k ↦ Lp.coeFn_smul (e k) (L (Pi.single k 1))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k : Fin d ↦ e k • L (Pi.single k 1)), hsmul] with x hx hs
  change matVecMul (oneShellTensor z m j x) e = L e x
  rw [hsum, hx]
  ext i
  simp only [matVecMul, one_shell_tensor_entry, Finset.sum_apply, hs,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Equation (4.5). The weak Dirichlet equation for a single shell, for every test and direction. -/
theorem one_shell_tensor_weak (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d)
    (ψ : ZeroTraceSobolev (cube z m)) :
    (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
      (matVecMul (oneShellTensor z m j x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (j x) e)) := by
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1,
    (Model.cube_isDomain z m).2.1⟩
  let f := (oneShell_memLp_forcing hU.2 j e).toLp (fun y ↦ matVecMul (j y) e)
  have hw := (eq_solution_iff U hU _ (oneShell_identity_elliptic U) 0 f
    (oneShellSolution z m j e)).1 rfl ψ
  have hf := (oneShell_memLp_forcing hU.2 j e).coeFn_toLp
  calc
    _ = ∫ x in U, vecDot (matVecMul (1 : Mat d) (0 +
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j e)) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x) := by
      apply integral_congr_ae
      filter_upwards [oneShellTensor_mulVec_ae z m j e] with x hx
      rw [zero_add, show matVecMul (1 : Mat d) _ = _ from Matrix.one_mulVec _, hx, vecDot_comm]
    _ = -(∫ x in U, vecDot (f x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)) := hw
    _ = _ := congrArg Neg.neg (integral_congr_ae (hf.mono fun x hx ↦ by
      change f x = matVecMul (j x) e at hx
      change vecDot (f x) _ = vecDot _ _
      rw [hx, vecDot_comm]))


/-- Equation (4.10). Testing the auxiliary zero-boundary Poisson equation with the shell solution
identifies the deterministic linear test of the shell gradient. -/
theorem one_shell_tensor_dual_test (z : Vec d) (m : ℤ) (j : ShellField d)
    (H : VectorL2 (cube z m)) (v : ZeroTraceSobolev (cube z m))
    (hv : ∀ ψ : ZeroTraceSobolev (cube z m),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)) =
      ∫ x in cube z m, vecDot (H x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x))
    (e : Vec d) :
    (∫ x in cube z m, vecDot (H x) (matVecMul (oneShellTensor z m j x) e)) =
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)
        (matVecMul (oneShellTensor z m j x) e)) ∧
    (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)
        (matVecMul (oneShellTensor z m j x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)
        (matVecMul (j x) e)) := by
  refine ⟨?_, one_shell_tensor_weak z m j e v⟩
  have he := oneShellTensor_mulVec_ae z m j e
  calc
    _ = ∫ x in cube z m, vecDot (H x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j e)) x) :=
      integral_congr_ae (he.mono fun x hx ↦ congrArg (vecDot (H x)) hx)
    _ = _ := (hv (oneShellSolution z m j e)).symm.trans
      (integral_congr_ae (he.mono fun x hx ↦ congrArg
        (vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) hx.symm))

end
end AZCondensed
