module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Model.Core.Cubes
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# `H¹ ⊆ H^{1/4}` for vector fields on a cube (Proposition 4.8, Step 4)

`sections/12-decay.tex:52-56` bounds `[·]_{H̲^{1/4}(V)}` of vector fields by `3^{3k/4}‖∇·‖_V`.
The scalar bound on the origin cube is `exists_fracSeminorm_le_l2_grad` (AZ); here it is translated
to the cube `x + □_l` and summed over the components.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ} [NeZero d]

private theorem lldec2_fracSeminorm_sq (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d)
    (hg : ∀ i, AEStronglyMeasurable (fun x ↦ g x i) (volume.restrict U)) :
    fracSeminorm s U g ^ 2 = ∑ i, fracSeminorm s U (fun x ↦ Pi.single 0 (g x i)) ^ 2 := by
  set μ := volume.restrict U with hμ
  set K : Vec d × Vec d → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (vecNorm (p.1 - p.2)) ^ (-((d : ℝ) + 2 * s)) with hK
  have hKm : Measurable K := by
    have h : Measurable fun p : Vec d × Vec d ↦ vecNorm (p.1 - p.2) := by
      unfold Homogenization.Book.Ch02.vecNorm
      fun_prop
    exact h.ennreal_ofReal.pow_const _
  set F : Fin d → Vec d × Vec d → ℝ≥0∞ := fun i p ↦
    ENNReal.ofReal ((g p.1 i - g p.2 i) ^ 2) * K p with hF
  have hFm (i : Fin d) : AEMeasurable (F i) (μ.prod μ) :=
    ((((hg i).comp_fst).sub ((hg i).comp_snd)).aemeasurable.pow_const 2).ennreal_ofReal.mul
      hKm.aemeasurable
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hone (i : Fin d) : fracSeminorm s U (fun x ↦ Pi.single 0 (g x i)) ^ 2 =
      (volume U)⁻¹ * ∫⁻ p, F i p ∂μ.prod μ := by
    rw [lintegral_prod _ (hFm i), fracSeminorm, hsq]
    refine congrArg _ (lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_)
    have h : vecNormSq (Pi.single (0 : Fin d) (g x i) - Pi.single 0 (g y i)) =
        (g x i - g y i) ^ 2 := by
      rw [← Pi.single_sub, vecNormSq, vecDot, Fintype.sum_eq_single 0]
      · rw [Pi.single_eq_same, sq]
      · intro j hj
        rw [Pi.single_eq_of_ne hj, mul_zero]
    simp only [hF, hK, h]
  have hsum (p : Vec d × Vec d) : ENNReal.ofReal (vecNormSq (g p.1 - g p.2)) * K p =
      ∑ i, F i p := by
    simp only [hF, vecNormSq, vecDot, Pi.sub_apply, ← sq]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_mul]
  simp only [hone, ← Finset.mul_sum]
  rw [fracSeminorm, hsq, ← lintegral_finsetSum' _ fun i _ ↦ hFm i]
  simp only [← hsum]
  rw [lintegral_prod]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hFm i).congr
    (ae_of_all _ fun p ↦ (hsum p).symm)

/-- `𝔥_{1/4}(Φ; x+□_l) ≤ C 3^{3l/4} ‖∇Φ‖_{L̲²(x+□_l)}` for a vector field with `H¹` components. -/
theorem lldec2_fracSeminorm_vec (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (Φ : Fin d → H1Function (cube x l)),
      fracSeminorm (1 / 4) (cube x l) (fun y i ↦ (Φ i).toFun y) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((3 / 4 : ℝ) * l) *
          Real.sqrt (∑ i, volumeAverage (cube x l) fun y ↦ vecNormSq ((Φ i).grad y))) := by
  obtain ⟨C, hC, H⟩ := exists_fracSeminorm_le_l2_grad d
  refine ⟨C, hC, fun x l Φ ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot : rotCube (1 : Mat d) x l = cube x l := compare_rotCube_one x l
  have hid (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have htid (v : Vec d) : matVecMul (matTranspose (1 : Mat d)) v = v := by
    rw [show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one]
    exact hid v
  have hone (i : Fin d) : fracSeminorm (1 / 4) (cube x l) (fun y ↦ Pi.single 0 ((Φ i).toFun y)) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((3 / 4 : ℝ) * l) *
        Real.sqrt (volumeAverage (cube x l) fun y ↦ vecNormSq ((Φ i).grad y))) := by
    have hopen : IsOpen (rotCube (1 : Mat d) x l) := (rotCube_isDomain h1 x l).1
    set u' : H1Function (rotCube (1 : Mat d) x l) := (Φ i).restrict hopen hrot.le with hu'
    set v := H1Function.rigidPull h1 x l u' with hv
    have hvfun (y : Vec d) : v.toFun y = (Φ i).toFun (y + x) := by
      rw [hv, H1Function.rigidPull_toFun, hid]
      rfl
    have hvgrad (y : Vec d) : v.grad y = (Φ i).grad (y + x) := by
      rw [hv, H1Function.rigidPull_grad, rigidPullVec, htid, hid, add_comm]
      rfl
    have hsemi : fracSeminorm (1 / 4) (openCubeSet (originCube d l)) (fun y ↦
        Pi.single 0 (v.toFun y)) =
        fracSeminorm (1 / 4) (cube x l) (fun y ↦ Pi.single 0 ((Φ i).toFun y)) := by
      have h := fracSeminorm_rigidPullVec h1 (1 / 4) x 0 l
        (fun y ↦ Pi.single 0 ((Φ i).toFun y))
      rw [add_zero, cube_zero_eq, hrot] at h
      rw [← h]
      refine congrArg _ (funext fun y ↦ ?_)
      rw [rigidPullVec, htid, hid, hvfun]
    have havg : volumeAverage (openCubeSet (originCube d l)) (fun y ↦ vecNormSq (v.grad y)) =
        volumeAverage (cube x l) fun y ↦ vecNormSq ((Φ i).grad y) := by
      have h := volumeAverage_dot_rigidPullVec h1 x 0 l (Φ i).grad (Φ i).grad
      rw [add_zero, cube_zero_eq, hrot] at h
      refine Eq.trans (congrArg _ (funext fun y ↦ ?_)) h
      rw [hvgrad, rigidPullVec, htid, hid, add_comm]
      rfl
    have h := H l (1 / 4) (by norm_num) (by norm_num) v
    rw [hsemi, havg] at h
    rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  set A : Fin d → ℝ := fun i ↦ volumeAverage (cube x l) fun y ↦ vecNormSq ((Φ i).grad y) with hA
  have hA0 (i : Fin d) : 0 ≤ A i :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hB : 0 ≤ C * (3 : ℝ) ^ ((3 / 4 : ℝ) * l) :=
    mul_nonneg hC.le (Real.rpow_nonneg three_pos.le _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [lldec2_fracSeminorm_sq _ _ _ fun i ↦ (Φ i).memL2.aestronglyMeasurable,
    ← ENNReal.ofReal_pow (mul_nonneg hB (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hA0 i), Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hA0 i)]
  refine Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left' (hone i) 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg hB (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt (hA0 i)]

end LagrangianIntermittency.Decay
