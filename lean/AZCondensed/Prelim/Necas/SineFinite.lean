module

public import AZCondensed.Prelim.Necas.SineGraph
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import Homogenization.Sobolev.Foundations.ZeroTraceAverages

/-! # Parseval identities for finite sine sums

The squared scalar, gradient, and Frobenius Hessian norms are the coefficient
energies weighted by `1`, `λ`, and `λ²`, respectively. The Laplacian has the
same squared norm as the Frobenius Hessian. -/

public section

open MeasureTheory Homogenization Real Set Filter DivergenceFormProcess.Form
open scoped InnerProductSpace Topology Pointwise

namespace AZCondensed.Necas

variable {d : ℕ} {a : Vec d} {L : ℝ}

private theorem memLp_sineSum (p : Fin d → ℕ) (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) :
    MemLp (fun x => ∑ k ∈ S, c k * sineMode a L p k x) 2 (volume.restrict (axisCube a L)) :=
  memLp_finsetSum _ fun k _ => (memLp_sineMode a L p k).const_mul _

private theorem norm_sq_sineSum (hL : 0 < L) (p : Fin d → ℕ) (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (hf : MemLp (fun x => ∑ k ∈ S, c k * sineMode a L p k x) 2
      (volume.restrict (axisCube a L))) :
    ‖hf.toLp _‖ ^ 2 = (L / 2) ^ d * ∑ k ∈ S, c k ^ 2 := by
  let V := (L / 2) ^ d
  have hV : 0 < V := pow_pos (half_pos hL) _
  have he : ∀ k, (√V) • sineLp a L p k = (memLp_sineMode a L p k).toLp _ := by
    intro k
    rw [sineLp, smul_smul, mul_inv_cancel₀ (sqrt_ne_zero'.2 hV), one_smul]
  have hcoe : ∀ k, ((c k * √V) • sineLp a L p k : Lp ℝ 2 (volume.restrict (axisCube a L))) =ᵐ[
      volume.restrict (axisCube a L)] fun x => c k * sineMode a L p k x := by
    intro k
    rw [← smul_smul, he]
    filter_upwards [Lp.coeFn_smul (c k) ((memLp_sineMode a L p k).toLp _),
      (memLp_sineMode a L p k).coeFn_toLp] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  have hLp : hf.toLp _ = ∑ k ∈ S, (c k * √V) • sineLp a L p k := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_fun_finsetSum S (fun k => (c k * √V) • sineLp a L p k),
      ae_all_iff.mpr hcoe] with x hx hy hz
    rw [hx, hy]
    exact Finset.sum_congr rfl fun k _ => (hz k).symm
  rw [hLp, ← real_inner_self_eq_norm_sq, (orthonormal_sineLp a L hL p).inner_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.conj_to_real]
  rw [← sq, mul_pow, sq_sqrt hV.le]
  ring

private theorem exists_sineCombination (hL : 0 < L) (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ∃ w : H10Function (axisCube a L),
      ZeroTraceSobolev.ofH10Function w = ∑ k ∈ S, c k • sineGraphMode hL k ∧
      w.toFun = (fun x => ∑ k ∈ S, c k * sineMode a L 0 k x) ∧
      w.grad = (fun x i => ∑ k ∈ S, (c k * sineFreq L k i) * sineMode a L (Pi.single i 1) k x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_, ?_⟩
    · apply ZeroTraceSobolev.ext
      · simp only [Finset.sum_empty, ZeroTraceSobolev.toL2_ofH10Function, map_zero]
        exact H1Function.toScalarL2_zero
      · simp only [Finset.sum_empty, ZeroTraceSobolev.gradient_ofH10Function, map_zero]
        exact H1Function.gradToHilbertVectorL2_zero
    · rfl
    · rfl
  | @insert k S hk ih =>
    obtain ⟨w, hw, hf, hg⟩ := ih
    let v := sineH10 (a := a) hL k
    refine ⟨c k • v + w, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hk, ← hw]
      apply ZeroTraceSobolev.ext
      · simp only [map_add, map_smul, ZeroTraceSobolev.toL2_ofH10Function, sineGraphMode]
        change (c k • v.toH1Function + w.toH1Function).toScalarL2 = _
        rw [H1Function.toScalarL2_add, H1Function.toScalarL2_smul]
      · simp only [map_add, map_smul, ZeroTraceSobolev.gradient_ofH10Function, sineGraphMode]
        change (c k • v.toH1Function + w.toH1Function).gradToHilbertVectorL2 = _
        rw [H1Function.gradToHilbertVectorL2_add, H1Function.gradToHilbertVectorL2_smul]
    · funext x
      change c k * v.toFun x + w.toFun x = _
      rw [hf, Finset.sum_insert hk, show v.toFun = sineMode a L 0 k from sineH10_toFun hL k]
    · funext x i
      change c k * v.grad x i + w.grad x i = _
      rw [hg, Finset.sum_insert hk, show v.grad = _ from sineH10_grad hL k]
      ring

private theorem grad_norm_sq_eq_sum (w : H1Function (axisCube a L)) :
    ‖w.gradToHilbertVectorL2‖ ^ 2 = ∑ i, ‖w.gradCoordToScalarL2 i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral, H1Function.gradCoordToScalarL2,
    Homogenization.toScalarL2, inner_toLp_eq_integral_mul, vecDot]
  exact integral_finsetSum _ fun i _ => (w.gradMemL2 i).integrable_mul (w.gradMemL2 i)

/-- Parseval for a finite sum of sine modes, realized by an H¹₀ function with a
weak Hessian. The Laplacian is the trace of the Hessian. -/
theorem exists_sineCombination_parseval (hL : 0 < L) (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ∃ w : H10Function (axisCube a L), ∃ H : HasWeakHessianOn (axisCube a L) w.toH1Function,
      ∃ hΔ : MemScalarL2 (axisCube a L) (fun x => ∑ i, H.hess i i x),
        ZeroTraceSobolev.ofH10Function w = ∑ k ∈ S, c k • sineGraphMode hL k ∧
        w.toFun = (fun x => ∑ k ∈ S, c k * sineMode a L 0 k x) ∧
        ‖w.toH1Function.toScalarL2‖ ^ 2 = (L / 2) ^ d * ∑ k ∈ S, c k ^ 2 ∧
        ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2 = (L / 2) ^ d * ∑ k ∈ S, c k ^ 2 * sineLambda L k ∧
        ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 = (L / 2) ^ d * ∑ k ∈ S, c k ^ 2 * sineLambda L k ^ 2 ∧
        ‖Homogenization.toScalarL2 hΔ‖ ^ 2 = (L / 2) ^ d * ∑ k ∈ S, c k ^ 2 * sineLambda L k ^ 2 := by
  obtain ⟨w, hw, hf, hg⟩ := exists_sineCombination (a := a) hL S c
  let D : Fin d → Fin d → Vec d → ℝ := fun i j x =>
    ∑ k ∈ S, (c k * sineFreq L k i * sineFreq L k j) *
      sineMode a L (Pi.single i 1 + Pi.single j 1) k x
  have hD : ∀ i j, MemScalarL2 (axisCube a L) (D i j) := fun i j => memLp_sineSum _ _ _
  have hweak : ∀ i j, HasWeakPartialDerivOn (axisCube a L) j (fun x => w.grad x i) (D i j) := by
    intro i j
    have hs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun x =>
        (c k * sineFreq L k i) * sineMode a L (Pi.single i 1) k x) :=
      fun k => contDiff_const.mul (contDiff_sineMode a L _ k)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => w.grad x i) := by
      rw [hg]
      exact ContDiff.sum fun k _ => hs k
    have hd : ∀ x, fderiv ℝ (fun y => w.grad y i) x (basisVec j) = D i j x := by
      intro x
      rw [hg, fderiv_fun_sum (fun k _ => (hs k).differentiable (by simp) |>.differentiableAt),
        _root_.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_const_mul ((contDiff_sineMode a L _ k).differentiable (by simp) x),
        smul_apply, smul_eq_mul, fderiv_sineMode, ← mul_assoc]
    simpa only [hd] using (HasWeakPartialDerivOn.of_contDiff (U := axisCube a L) (i := j)
      (hsm.of_le (by simp)))
  let H : HasWeakHessianOn (axisCube a L) w.toH1Function := ⟨D, hD, hweak⟩
  have htrace : (fun x => ∑ i, H.hess i i x) = fun x =>
      ∑ k ∈ S, (-(c k * sineLambda L k)) * sineMode a L 0 k x := by
    funext x
    change ∑ i, D i i x = _
    simp only [D, sineMode_twice]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sineLambda, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hΔ : MemScalarL2 (axisCube a L) (fun x => ∑ i, H.hess i i x) := by
    rw [htrace]
    exact memLp_sineSum _ _ _
  refine ⟨w, H, hΔ, hw, hf, ?_, ?_, ?_, ?_⟩
  · change ‖w.toH1Function.memL2.toLp _‖ ^ 2 = _
    have he := norm_sq_sineSum hL 0 S c (memLp_sineSum (a := a) (L := L) 0 S c)
    rw [← he]
    congr 2
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun hf x)
  · rw [grad_norm_sq_eq_sum]
    have he : ∀ i, ‖w.toH1Function.gradCoordToScalarL2 i‖ ^ 2 =
        (L / 2) ^ d * ∑ k ∈ S, (c k * sineFreq L k i) ^ 2 := by
      intro i
      have h := norm_sq_sineSum hL (Pi.single i 1) S (fun k => c k * sineFreq L k i)
        (memLp_sineSum (a := a) (L := L) (Pi.single i 1) S (fun k => c k * sineFreq L k i))
      rw [← h]
      congr 2
      exact MemLp.toLp_congr (w.gradMemL2 i) _ (ae_of_all _ fun x => congrFun (congrFun hg x) i)
    simp only [he, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sineLambda, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
  · have he : ∀ i j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 =
        (L / 2) ^ d * ∑ k ∈ S, (c k * sineFreq L k i * sineFreq L k j) ^ 2 :=
      fun i j => norm_sq_sineSum hL _ _ _ (hD i j)
    simp only [he, ← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_pow]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sineLambda]
    ring
  · change ‖hΔ.toLp _‖ ^ 2 = _
    calc ‖hΔ.toLp _‖ ^ 2 = ‖(memLp_sineSum (a := a) (L := L) 0 S
        (fun k => -(c k * sineLambda L k))).toLp _‖ ^ 2 := by
          congr 2
          exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun htrace x)
      _ = _ := by
        rw [norm_sq_sineSum hL]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [neg_sq, mul_pow]

end AZCondensed.Necas
