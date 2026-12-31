module

public import QuenchedIntermittency.Ext.UpdB.OrderResponse.Sine
public import QuenchedIntermittency.Ext.UpdB.OrderResponse.ShellTest
public import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Shell.ScaleLaw
import AnomalousScaling.Fresh.Shell.Matrix

/-! # The response coefficient of a single sine mode -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.SubGaussian SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- A sine coefficient of the response to a translated shell is measurable and
gains the reciprocal square root of the Dirichlet eigenvalue. -/
theorem qordShellModeResponse :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ (k : ℤ) (ξ x : Vec d), vecNorm ξ = 1 →
      ∀ (Q : TriadicCube d) (v : (ℤ → ShellField d) → H10Function (openCubeSet Q)),
      (∀ ω, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (openCubeSet Q)
        (v ω).toH1Function (fun z ↦ matVecMul (ω k (z + x)) ξ)) →
      ∀ i : CellpairSineIndex d,
      let Y := fun ω ↦ ⟪cellpairSineLp Q i, (v ω).toH1Function.toScalarL2⟫_ℝ
      Measurable Y ∧ psi2Norm Y M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
          (Real.sqrt (cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val))⁻¹) := by
  obtain ⟨C, hC, htest⟩ := qordShellTest (d := d)
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM hRot k ξ x hξ Q v hv i Y
  let U := openCubeSet Q
  let eig := cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val
  have heig : 0 < eig := by
    refine lt_of_lt_of_le ?_ (cellpair_dirichlet_eigenvalue_lower_bound _ i.prop)
    have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hR : 0 < cubeScaleFactor Q := by
      rw [cubeScaleFactor_eq_two_mul_cubeRadius]
      exact mul_pos (by norm_num) (cubeRadius_pos Q)
    positivity [Real.pi_pos]
  obtain ⟨e, he, heq⟩ := qordSineModeTest Q i
  have hnorm : ‖e.toH1Function.gradToHilbertVectorL2‖ = Real.sqrt eig := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [← real_inner_self_eq_norm_sq, heq e, he, Real.sq_sqrt heig.le,
      (orthonormal_iff_ite.mp (LagrangianIntermittency.floor_orthonormal_cubeSine Q)) i i,
      ite_eq_left rfl, mul_one]
  let T := envPull (1 : Mat d) x
  let F (ω : ℤ → ShellField d) := ∫ z in U, vecDot (matVecMul (ω k z) ξ) (e.toH1Function.grad z)
  have heval (ω : ℤ → ShellField d) (z : Vec d) : T ω k z = ω k (z + x) := by
    change shellPull (1 : Mat d) x (ω k) z = _
    rw [shellPull_apply, rigidPull, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matVecMul_one]
  have hY : Y = (-eig⁻¹) • (F ∘ T) := by
    funext ω
    have h := (isDivFormWeakSolutionOn_def.1 (hv ω)) e
    simp only [matVecMul_one] at h
    change (∫ z in U, vecDot ((v ω).toH1Function.grad z) (e.toH1Function.grad z)) = _ at h
    have hinner : ⟪e.toH1Function.gradToHilbertVectorL2, (v ω).toH1Function.gradToHilbertVectorL2⟫_ℝ =
        ∫ z in U, vecDot ((v ω).toH1Function.grad z) (e.toH1Function.grad z) := by
      rw [real_inner_comm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(v ω).toH1Function.coeFn_gradToHilbertVectorL2, e.toH1Function.coeFn_gradToHilbertVectorL2]
        with z hz hz'
      rw [hz, hz', HilbertVec.inner_def]
      rfl
    have heω : eig * Y ω = -(F (T ω)) := by
      rw [← heq (v ω), hinner, h]
      simp only [F, heval, U]
    change Y ω = -eig⁻¹ * F (T ω)
    calc
      Y ω = eig⁻¹ * (eig * Y ω) := by rw [← mul_assoc, inv_mul_cancel₀ heig.ne', one_mul]
      _ = _ := by rw [heω, mul_neg, neg_mul]
  have hTm : Measurable T := measurable_envPull _ _
  have hTlaw : Measure.map T M.P.toMeasure = M.P.toMeasure := map_envPull M hRot (one_mem _) x
  obtain ⟨hm, hb⟩ := htest M γ cstar hM k ξ hξ (measurableSet_openCubeSet Q) (isBounded_openCubeSet Q) e.toH1Function
  have hFm : Measurable F := hm
  have hψ : psi2Norm (F ∘ T) M.P.toMeasure = psi2Norm F M.P.toMeasure :=
    Prelim.Shell.psi2Norm_comp_eq_of_map_eq hTm measurable_id (by rw [hTlaw, Measure.map_id]) hFm
  rw [hY]
  refine ⟨(hFm.comp hTm).const_mul _, ?_⟩
  change psi2Norm (fun ω ↦ (-eig⁻¹) • (F ∘ T) ω) M.P.toMeasure ≤ _
  rw [psi2Norm_const_smul, hψ, abs_neg, abs_of_nonneg (inv_nonneg.2 heig.le)]
  have hb' : psi2Norm F M.P.toMeasure ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) * Real.sqrt eig) := by
    rw [← hnorm]
    exact hb
  refine (mul_le_mul_right hb' _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 heig.le)]
  congr 1
  have hs : Real.sqrt eig ≠ 0 := (Real.sqrt_pos.2 heig).ne'
  change eig⁻¹ * (_ * Real.sqrt eig) = _ * (Real.sqrt eig)⁻¹
  rw [show eig⁻¹ = (Real.sqrt eig)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt heig.le]]
  field_simp

end QuenchedIntermittency
